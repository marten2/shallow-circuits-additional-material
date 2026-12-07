module

public import DepthReduction.Uniform.TerminalMergePrepWriteEmit
public import DepthReduction.Uniform.TerminalMergePrepWriteGlobalAction

/-! # Native compilation of a source-numbered cubic write bank -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode TerminalInput TerminalNameFlatten TerminalSeedSerialize TerminalNamedCut
  TerminalCompose TerminalSerializedChain SerializedScan TerminalOrigins TerminalSerializedBank
  Manuscript Manuscript.Pair Paper.Composition

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Give the cubic bank its logical width. The native serializer allocates
three work wires per cubic occurrence, after the last logical wire. -/
@[no_expose] def cubicWriteMiddle (base : Transducer) (logical : Query) : Transducer :=
  terminalBankSerializer.comp ((unaryStream logical).append base)

/-- Bookend the emitted cubic phase bank with Hadamards on all distinct
last-literal wires. -/
@[no_expose] def cubicWriteSandwich (base : Transducer) (logical : Query) : Transducer :=
  let middle := cubicWriteMiddle base logical
  let width := queryThrough logicalWidthQuery middle
  let book := oneWriteClock (prepWriteTargetH base width)
  let clocks := (suffixSerializer (unary 0 1)).comp middle
  (unaryStream width).append (countedClockAppend (countedClockAppend book clocks) book)

/-- The compiler's executable form, with target-H clock on each side. -/
def cubicWriteProgram {n : ℕ} (p : Poly (Fin n)) : Program (Fin (n+(bankSlots p).length)) :=
  let targets := (p.map (List.map Fin.val)).map fun r => r[2]?.getD 0
  let h := sortedBoundary (fun j : Fin (n+(bankSlots p).length) => decide (j.val ∈ targets))
  [h] ++ terminalBankProgram p ++ [h]

theorem cubicWriteSandwich_output (base : Transducer) (logical : Query) (t : Input)
    {n : ℕ} (p : Poly (Fin n)) (prefixExact : logical.eval t 0 = n)
    (cubic : ∀ term ∈ p, (term : List (Fin n)).length = 3)
    (bankBytes : base.output t =
      Input.ofList (putBank (p.map (List.map Fin.val))))
    :
    (cubicWriteSandwich base logical).output t = Input.ofList (encode (cubicWriteProgram p)).bits := by
  let code := terminalBankCode p
  let mid := cubicWriteMiddle base logical
  have midBytes : mid.output t = Input.ofList (terminalBankCode p).bits := by
    rw [show mid = cubicWriteMiddle base logical from rfl, cubicWriteMiddle,Transducer.comp_output,
      Transducer.append_output,unaryStream_output,prefixExact,bankBytes,Input.append_ofList]
    exact terminalBankSerializer_output p (fun a ha => (cubic a ha).trans_le (by decide))
  let width := queryThrough logicalWidthQuery mid
  let clock := (suffixSerializer (unary 0 1)).comp mid
  let num := p.map (List.map Fin.val)
  let targets := num.map fun r => r[2]?.getD 0
  let h := sortedBoundary (fun j : Fin (n+(bankSlots p).length) => decide (j.val ∈ targets))
  let codes := h.gates.map GateCode.encode
  let book := oneWriteClock (prepWriteTargetH base width)
  have size : width.eval t 0 = n+(bankSlots p).length := by
    change logicalWidthQuery.eval (mid.output t) 0 = _
    rw [show mid.output t = Input.ofList code.bits from midBytes]
    exact readFirstUnary _ _
  have terms (r : List ℕ) (hr : r ∈ num) : r.length = 3 := by
    obtain ⟨term,member,rfl⟩ := List.mem_map.mp (show r ∈ p.map (List.map Fin.val) from hr)
    rw [List.length_map,cubic term member]
  have gates : book.output t = Input.ofList (putList (putList putGate) [codes]) :=
    oneWriteClock_output _ _ _ (prepWriteTargetH_output base width t num bankBytes terms _ size)
  have midClock : clock.output t = Input.ofList (putList (putList putGate) code.clocks) := by
    rw [show clock = (suffixSerializer (unary 0 1)).comp mid from rfl,Transducer.comp_output,
      show mid.output t = Input.ofList code.bits from midBytes]
    exact stripUnary_output _ _
  have composition := countedClockAppend_output _ book t _ _
    (countedClockAppend_output book clock t _ _ gates midClock) gates
  let prog := [h] ++ terminalBankProgram p ++ [h]
  have out : (cubicWriteSandwich base logical).output t =
      Input.ofList (encode prog).bits := by
    rw [cubicWriteSandwich,Transducer.append_output,unaryStream_output,show
      (queryThrough logicalWidthQuery mid).eval t 0 = _ from size,composition,Input.append_ofList]
    simp only [bits,encode,prog,List.map_append,List.map_cons,List.map_nil]
    rw [show (List.map (fun l : Layer (Fin (n+(bankSlots p).length)) => l.gates.map GateCode.encode)
        (terminalBankProgram p)) = code.clocks from congrArg CircuitCode.clocks (terminalBankCode_encode p)]
  exact out


theorem cubicWriteSandwich_read (base : Transducer) (logical : Query) (t : Input)
    {n : ℕ} (p : Poly (Fin n)) (logicalWidth : logical.eval t 0 = n)
    (cubic : ∀ term ∈ p, (term : List (Fin n)).length = 3)
    (bankBytes : base.output t = Input.ofList (putBank (p.map (List.map Fin.val)))) :
    read ((cubicWriteSandwich base logical).output t).toList =
      some ⟨n+(bankSlots p).length,cubicWriteProgram p⟩ := by
  rw [cubicWriteSandwich_output base logical t p logicalWidth cubic bankBytes,
    Input.toList_ofList,read_encode_bits]

theorem cubicWriteProgram_depth {n : ℕ} (p : Poly (Fin n))
    (cubic : ∀ term ∈ p, (term : List (Fin n)).length = 3) : depth (cubicWriteProgram p) ≤ 13 := by
  have middle := NativeBank.compile_depth_cubic p (fun term present => (cubic term present).le)
    (fun term present nil => by simpa [nil] using cubic term present)
  rw [← terminalBankCode_depth] at middle
  have eq := congrArg (fun c : CircuitCode => c.clocks.length) (terminalBankCode_encode p)
  simp only [encode,List.length_map] at eq
  change depth (terminalBankProgram p) = _ at eq
  unfold cubicWriteProgram
  simp only [depth,List.length_append,List.length_cons,List.length_nil]
  change 1 + depth (terminalBankProgram p) + 1 ≤ 13
  omega

/-- The compiled bank implements a placed quadratic write on arbitrary
prefix kets. The serializer's private suffix starts and ends at zero. -/
theorem cubicWriteProgram_exact {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
    {n : ℕ} (ps : B → Poly A) (e : A ⊕ B ↪ Fin n)
    (quadratic : ∀ b t, t ∈ ps b → t.length = 2) (p : Poly (Fin n))
    (perm : p.Perm (rename e (CoherentWrite.polynomial ps CoherentWrite.controls)))
    (cubic : ∀ term ∈ p, (term : List (Fin n)).length = 3) (ψ : Ket (Fin n)) :
    let lay := (Equiv.sumCongr (Equiv.refl (Fin n)) (bankNumbering p)).trans finSumFinEquiv
    run (cubicWriteProgram p) (relabel lay (cleanInput ψ)) =
      relabel lay (cleanInput (fun x =>
        ψ (glue e (CoherentWrite.move (CoherentWrite.values ps) CoherentWrite.controls (x ∘ e)) x))) := by
  let targets := (p.map (List.map Fin.val)).map (fun r => r[2]?.getD 0)
  have within : ∀ i ∈ targets, i < n := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
    obtain ⟨term,member,rfl⟩ := List.mem_map.mp hr
    have length : 2 < term.length := by rw [cubic _ member]; decide
    rw [List.getElem?_eq_getElem (by simp only [List.length_map]; exact length),
      Option.getD_some,List.getElem_map]
    exact (term[2]).isLt
  have act := prepWriteSandwich_action p targets within ψ
  exact act.trans (congrArg (fun f => relabel _ (cleanInput f))
    (numberedCoherentWrite_action ps e quadratic p perm ψ))

theorem cubicWriteSandwich_workspace (base : Transducer) (logical : Query) :
    ∃ C, ∀ n, (cubicWriteSandwich base logical).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(cubicWriteSandwich base logical).workspaceBits_le⟩

end

end DepthReduction.Uniform.TerminalMergeReceiver

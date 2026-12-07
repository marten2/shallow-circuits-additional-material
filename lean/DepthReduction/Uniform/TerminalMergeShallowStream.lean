module

public import DepthReduction.Uniform.TerminalMergeCompilerStream
public import DepthReduction.Uniform.TerminalMergeFixedFootprint

/-! # Explicit variable-round workspace for the shallow ordinary compiler -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode Bank Manuscript MergeViewDriver
open TerminalInput TerminalMergeRecords TerminalOrdinaryElimination TerminalSourceOrdinaryFrame

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private theorem viewBound {stages : ℕ} (root : Input) (out : Fin stages → Input) (v : Fin stages)
    (view : View v.val) (B : ℕ) (rootBound : root.length ≤ B)
    (each : ∀ u, (out u).length ≤ B) :
    (view.tape v root out).length ≤ 3*B+1 := by
  have atom (a : Atom v.val) : (a.tape v root out).length ≤ B := by
    cases a with
    | none => exact rootBound
    | some u => exact each (previous v u)
  cases view with
  | plain a => exact (atom a).trans (by omega)
  | paired a b =>
    change (TerminalMergeVirtualPair.frame (a.tape v root out) (b.tape v root out)).length ≤ _
    rw [TerminalMergeVirtualPair.frame_length]
    have ha := atom a
    have hb := atom b
    omega

/-- All input and output views, including the framed child inputs, are
polynomial in the original wire scale. This is derived from the exact
compiled byte footprint and does not price nested syntax. -/
theorem ordinaryCompilerGraph_shallow_tape_bound (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (_ : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      ∀ v, ((compilerGraphView j v).tape v root (compilerGraphTape j root)).length ≤ C*(n+2)^E ∧
        (compilerGraphTape j root v).length ≤ C*(n+2)^E := by
  obtain ⟨A,S,raw⟩ := ordinaryShallow_compact_tapes_bounded K
  obtain ⟨F,H,compiled⟩ := ordinaryFixedViewCompiler_shallow_lengths K
  let c := A+F+(5*K+2)
  let d := max (max S H) 4
  refine ⟨3*c+1,d,?_⟩
  intro n p ord shallow root j v
  let L := n+2
  let B := c*L^d
  have lp : 0 < L := by dsimp [L]; omega
  have one : 1 ≤ L^d := Nat.one_le_pow _ _ lp
  have zero := ordinaryShallow_encode_length p shallow
  change root.length+2 ≤ (5*K+2)*L^4 at zero
  have rootSize : root.length ≤ B :=
    (Nat.le_add_right root.length 2).trans (zero.trans
      (Nat.mul_le_mul (by dsimp [c]; omega) (Nat.pow_le_pow_right lp (le_max_right ..))))
  have cut : j = max 1 (passes (ordinaryBodyState p).chain.banks.length) := ordinaryMergeRoundCount_eval p
  have each (u : MergeVertex j) : (compilerGraphTape j root u).length ≤ B := by
    by_cases earlier : u.val ≤ j
    · have h := raw p ord shallow u.val (cut ▸ earlier)
      rw [compilerGraphTape,ite_eq_left earlier]
      have m : (operandTapeAt root u.val).length+2 ≤ A*L^S := h
      exact (Nat.le_add_right _ _).trans (m.trans
        (Nat.mul_le_mul (by dsimp [c]; omega) (Nat.pow_le_pow_right lp ((le_max_left ..).trans (le_max_left ..)))))
    · let i := 2*j+1-u.val
      have fit : i ≤ j := by dsimp [i]; omega
      have h := compiled p ord shallow i (cut ▸ fit)
      rw [compilerGraphTape,ite_eq_right earlier]
      change (fixedViewCompiler (u.val-(j+1)) (operandTapeAt root i)).length ≤ _
      have e : u.val-(j+1) = j-i := by dsimp [i]; omega
      rw [e]
      have m : (fixedViewCompiler (j-i) (operandTapeAt root i)).length ≤ F*L^H := by
        rw [← cut] at h
        exact h
      exact m.trans (Nat.mul_le_mul (by dsimp [c]; omega)
        (Nat.pow_le_pow_right lp ((le_max_right ..).trans (le_max_left ..))))
  have upper : 3*B+1 ≤ (3*c+1)*L^d := by
    change 3*(c*L^d)+1 ≤ _
    rw [Nat.add_mul (3*c) 1,one_mul,Nat.mul_assoc]
    exact Nat.add_le_add_left one _
  have extend : B ≤ (3*c+1)*L^d :=
    (Nat.le_add_right B 1).trans ((Nat.add_le_add_right ((Nat.le_mul_of_pos_left B (by decide)) : B ≤ 3*B) 1).trans upper)
  exact ⟨(viewBound _ _ _ _ _ rootSize each).trans upper,(each v).trans extend⟩

private theorem ordinaryMergeCount_log {n K : ℕ} (p : Program (Fin n))
    (shallow : (p.length+1)^2 ≤ K*(n+2).log2) :
    ordinaryMergeRoundCount.eval (Input.ofList (encode p).bits) 0 ≤
      ((K*(n+2).log2)+2).log2+1 := by
  let m := (ordinaryBodyState p).chain.banks.length
  have mEq : m = p.length+1 := by
    rw [show m = (Elim.elimChain (orderedRelayChain p)).banks.length from rfl,Elim.elim_length]
    exact tapeRelayBanks_length p
  have small : m ≤ K*(n+2).log2 := by rw [mEq]; exact (by nlinarith : p.length+1 ≤ (p.length+1)^2).trans shallow
  have power : 2^passes m ≤ K*(n+2).log2+2 := (passes_power m).trans (by omega)
  rw [ordinaryMergeRoundCount_eval]
  change max 1 (passes m) ≤ _
  exact max_le (by omega) ((Nat.le_log2 (by omega)).2 power |>.trans (Nat.le_succ _))

/-- One write-only evaluation scheme with four fixed local instruction
tables. For a fixed shallow family the word exponent is constant. -/
theorem ordinaryCompilerGraph_shallow_stream (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (_ : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g)
      (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      let size := C*(root.length+2)^E
      let machine := compilerGraphPlan j size
      let enough := compilerGraphCapacity_enough size
      let s := 2*j+2
      (∃ cache : Cache s (compilerGraphCapacity size),
        Bootstrap.Finishes (Bootstrap.next machine enough root) (Bootstrap.initial enough (by omega)) cache ∧
        Writer.Writes (Writer.next machine enough root cache (compilerGraphTarget j))
          (Writer.initial enough (compilerGraphTarget j) cache) ((ordinaryFixedMergeCompiler j).output root).toList) ∧
      MergeViewDriver.Packet.bits compilerGraphSlots (compilerGraphCapacity size) s ≤
        (s+1)*Nat.clog 2 s+Nat.clog 2 (s+1)+2+
          ((compilerGraphSlots+1)*(s+1)+1)*(compilerGraphDegree+1)*Nat.clog 2 (size+2) ∧
      j ≤ ((K*(n+2).log2)+2).log2+1 := by
  obtain ⟨C,E,h⟩ := ordinaryCompilerGraph_shallow_tape_bound K
  refine ⟨C,E,?_⟩
  intro n p ord shallow
  let root := Input.ofList (encode p).bits
  let j := ordinaryMergeRoundCount.eval root 0
  have bounds := h p ord shallow
  dsimp only
  have rootWidth : n ≤ root.length := by
    change n ≤ (encode p).bits.length
    simp [bits,encode,putNat,putList]
  have enlarge : C*(n+2)^E ≤ C*(root.length+2)^E :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  refine ⟨ordinaryCompilerGraph_stream p _ ord (fun v => (bounds v).1.trans enlarge)
    (fun v => (bounds v).2.trans enlarge),?_,?_⟩
  · exact MergeViewDriver.Packet.bits_le compilerGraphSlots (compilerGraphCapacity _) (2*j+2)
      _ (compilerGraphDegree+1) (le_refl _)
  · exact ordinaryMergeCount_log p shallow

private theorem clog_monomial (x n a e : ℕ) (fits : x ≤ a*(n+2)^e) :
    Nat.clog 2 x ≤ (Nat.clog 2 a+e)*Nat.clog 2 (n+2) := by
  apply Nat.clog_le_of_le_pow
  let lg := Nat.clog 2 (n+2)
  have size := Nat.le_pow_clog (by decide : 1 < 2) (n+2)
  have scale : 1 ≤ lg :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 (show 2^0 < n+2 by omega)
  have room : a ≤ 2^(Nat.clog 2 a*lg) :=
    (Nat.le_pow_clog (by decide : 1 < 2) a).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ scale))
  calc
    x ≤ a*(n+2)^e := fits
    _ ≤ 2^(Nat.clog 2 a*lg)*(2^lg)^e := Nat.mul_le_mul room (Nat.pow_le_pow_left size _)
    _ = _ := by
      change _ = 2^((Nat.clog 2 a+e)*lg)
      rw [← Nat.pow_mul,← Nat.pow_add]
      congr 1
      ring


/-- The formula for physical state bits implies a bound linear in
the actual number of merge rounds times the logarithm of wire count.
The cutoff theorem bounds that round count by the logarithm of a
quantity already logarithmic in n. -/
theorem ordinaryCompilerGraph_space_linear (K C E : ℕ) :
    ∃ B, ∀ {n : ℕ} (p : Program (Fin n)) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      let j := ordinaryMergeRoundCount.eval root 0
      MergeViewDriver.Packet.bits compilerGraphSlots
        (compilerGraphCapacity (C*(root.length+2)^E)) (2*j+2) ≤ B*(j+1)*Nat.clog 2 (n+2) := by
  let idBits := Nat.clog 2 (2*K+3)+1
  let wordBits := (compilerGraphDegree+1)*(Nat.clog 2 (C*(5*K+2)^E+2)+4*E)
  refine ⟨4*idBits+2+(3*(compilerGraphSlots+1)+1)*wordBits,?_⟩
  intro n p shallow root j
  let s := 2*j+2
  let size := C*(root.length+2)^E
  let L := n+2
  let lg := Nat.clog 2 L
  let h := j+1
  have lpos : 0 < L := by dsimp [L]; omega
  have logPos : 1 ≤ lg := by
    have e := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 (show 2^0 < L by dsimp [L]; omega)
    exact e
  have dep : p.length+1 ≤ K*L :=
    (show p.length+1 ≤ (p.length+1)^2 by nlinarith).trans
      (shallow.trans (Nat.mul_le_mul_left _ (Nat.log2_le_self _)))
  have count : j ≤ p.length+1 := by
    let m := (ordinaryBodyState p).chain.banks.length
    have mEq : m = p.length+1 := by
      rw [show m = (Elim.elimChain (orderedRelayChain p)).banks.length from rfl,Elim.elim_length]
      exact tapeRelayBanks_length p
    have jEq : j = max 1 (passes m) := ordinaryMergeRoundCount_eval p
    have bound := (Nat.lt_two_pow_self (n := passes m)).le.trans (passes_power m)
    rw [jEq,mEq] at *
    omega
  have idUpper : Nat.clog 2 (s+1) ≤ idBits*lg := by
    apply clog_monomial _ n (2*K+3) 1
    rw [pow_one]
    change 2*j+2+1 ≤ (2*K+3)*L
    rw [Nat.add_mul,Nat.mul_assoc]
    have jc := count.trans dep
    dsimp [L] at *
    omega
  have curId : Nat.clog 2 s ≤ idBits*lg :=
    (Nat.clog_mono_right 2 (Nat.le_succ _)).trans idUpper
  have enc := ordinaryShallow_encode_length p shallow
  have sizeUpper : size+2 ≤ (C*(5*K+2)^E+2)*L^(4*E) := by
    have large : (root.length+2)^E ≤ (5*K+2)^E*L^(4*E) := by
      rw [pow_mul,← mul_pow]
      exact Nat.pow_le_pow_left enc _
    change C*(root.length+2)^E+2 ≤ _
    have z := Nat.mul_le_mul_left 2 (Nat.one_le_pow (4*E) L lpos)
    calc
      _ ≤ C*((5*K+2)^E*L^(4*E))+2*L^(4*E) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ large) (by simpa using z)
      _ = _ := by ring
  have sizeLog : Nat.clog 2 (size+2) ≤ (Nat.clog 2 (C*(5*K+2)^E+2)+4*E)*lg :=
    clog_monomial _ n _ _ sizeUpper
  have words : Nat.clog 2 (compilerGraphCapacity size) ≤ wordBits*lg := by
    have powLog : Nat.clog 2 (compilerGraphCapacity size) ≤
        (compilerGraphDegree+1)*Nat.clog 2 (size+2) := by
      apply Nat.clog_le_of_le_pow
      unfold compilerGraphCapacity
      rw [Nat.mul_comm, Nat.pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    exact powLog.trans (by unfold wordBits; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ sizeLog)
  let slots := compilerGraphSlots+1
  have live : s+1 ≤ 3*h := by dsimp [s,h]; omega
  have frameCost : slots*(s+1)+1 ≤ (3*slots+1)*h := by
    have hpos : 1 ≤ h := by dsimp [h]; omega
    calc
      _ ≤ slots*(3*h)+h := Nat.add_le_add (Nat.mul_le_mul_left _ live) hpos
      _ = _ := by ring
  have frameBound : (slots*(s+1)+1)*Nat.clog 2 (compilerGraphCapacity size) ≤
      ((3*slots+1)*wordBits)*h*lg := by
    calc
      _ ≤ ((3*slots+1)*h)*(wordBits*lg) := Nat.mul_le_mul frameCost words
      _ = _ := by ring
  have ordinals : (s+1)*Nat.clog 2 s+Nat.clog 2 (s+1) ≤ (4*idBits)*h*lg := by
    have t1 := Nat.mul_le_mul live curId
    have t2 : Nat.clog 2 (s+1) ≤ h*(idBits*lg) :=
      idUpper.trans (Nat.le_mul_of_pos_left _ (by dsimp [h]; omega))
    calc
      _ ≤ (3*h)*(idBits*lg)+h*(idBits*lg) := Nat.add_le_add t1 t2
      _ = _ := by ring
  have tag : 2 ≤ 2*h*lg := by
    have hpos : 1 ≤ h := by dsimp [h]; omega
    simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpos) logPos
  change (s+1)*Nat.clog 2 s+Nat.clog 2 (s+1)+2+
    (slots*(s+1)+1)*Nat.clog 2 (compilerGraphCapacity size) ≤ _
  calc
    _ ≤ (4*idBits)*h*lg + 2*h*lg + ((3*slots+1)*wordBits)*h*lg :=
      Nat.add_le_add (Nat.add_le_add ordinals tag) frameBound
    _ = _ := by
      change _ = (4*idBits+2+(3*slots+1)*wordBits)*h*lg
      ring

end

end DepthReduction.Uniform.TerminalMergeReceiver

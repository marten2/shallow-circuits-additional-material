module

public import DepthReduction.Uniform.SerializedSeedCutEmit
public import DepthReduction.Uniform.CliffordValidation
public import DepthReduction.Uniform.TerminalNamedCutEndpoint

/-! # Framing source-generated seed banks and cuts

The same flat bank names supply the cut filters. The outer composition
keeps the original named bank records and supplies the new nested
header and cut table for the checked terminal name-and-wire parser.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalSourceNamedFrame

open Circuit CircuitCode SerializedScan TerminalNameRank TerminalNameFlatten TerminalNamedCut
  TerminalSerializedChain SerializedSeedNames SerializedSeedCutEmit TerminalCompose

def bankPayload : Transducer := suffixSerializer (unary 0 1)

theorem bankPayload_output (banks : NamedBanks) :
    bankPayload.output (nestedNameTape banks) = Input.ofList (banks.flatMap putBank) := by
  apply suffixSerializer_output
  dsimp only
  intro pos _
  let input := nestedNameTape banks
  let cap := (input.length+2)^3
  have bound : input.length+2 ≤ cap :=
    by simpa [cap] using Nat.pow_le_pow_right (by omega : 0 < input.length+2) (by decide : 1 ≤ (3:ℕ))
  let positive : 0 < cap := by omega
  let s : Fin 4 → Fin cap := fun _ => ⟨0,positive⟩
  have tape : input = Input.ofList ([] ++ putNat banks.length ++ banks.flatMap putBank) := rfl
  change (((unary (0 : Fin 4) 1).run positive input pos s) 0).val = _
  simpa only [List.length_nil, Nat.zero_add] using
    (unary_correct input pos (by omega) s 0 1 (by decide) [] (banks.flatMap putBank)
      banks.length tape (by omega) rfl).1

def emittedBankCount (banks : Transducer) : Query := queryThrough logicalWidthQuery banks

theorem emittedBankCount_eval (banks : Transducer) (input : Input) (values : NamedBanks)
    (exactBanks : banks.output input = nestedNameTape values) :
    (emittedBankCount banks).eval input 0 = values.length := by
  change logicalWidthQuery.eval (banks.output input) 0 = _
  rw [exactBanks]
  exact readFirstUnary values.length (values.flatMap putBank)

/-- The terminal form starts at boundary 1. The merge form starts at
boundary 0 and includes the additional leading cut. -/
def sourceCutCount (merge : Bool) (banks : Transducer) : Query :=
  if merge then .addLengths (emittedBankCount banks) oneValue else emittedBankCount banks

theorem sourceCutCount_eval (merge : Bool) (banks : Transducer) (input : Input) (values : NamedBanks)
    (exactBanks : banks.output input = nestedNameTape values) :
    (sourceCutCount merge banks).eval input 0 = values.length + merge.toNat := by
  cases merge <;> simp [sourceCutCount, Query.eval, emittedBankCount_eval banks input values exactBanks,
    oneValue, CounterMachine.eval, Code.run, Expr.eval, CounterMachine.capacity,
    Nat.mod_eq_of_lt (by omega : 1 < input.length+2)]

def sourceCutTable (merge : Bool) (width : Query) (banks : Transducer) : Transducer :=
  (cutTableSerializer (if merge then 0 else 1)).comp
    (((unaryStream width).append (unaryStream (sourceCutCount merge banks))).append
      (flattenNameTape.comp banks))

def sourceCuts (merge : Bool) (n : ℕ) (banks : NamedBanks) : List (List ℕ) :=
  cutRows n (if merge then 0 else 1) (banks.length + merge.toNat) (flatNames banks)

theorem sourceCutTable_output (merge : Bool) (width : Query) (banks : Transducer)
    (input : Input) (n : ℕ) (values : NamedBanks)
    (exactWidth : width.eval input 0 = n)
    (exactBanks : banks.output input = nestedNameTape values) :
    (sourceCutTable merge width banks).output input = Input.ofList (putBank (sourceCuts merge n values)) := by
  rw [sourceCutTable, Transducer.comp_output]
  simp only [Transducer.append_output, unaryStream_output, exactWidth, sourceCutCount_eval merge banks input
    values exactBanks, Transducer.comp_output, exactBanks, flattenNameTape_run, nameTape, Input.append_ofList]
  change (cutTableSerializer (if merge then 0 else 1)).output
    (cutTableInput n (values.length+merge.toNat) (flatNames values)) = _
  exact cutTableSerializer_output n (if merge then 0 else 1) _ _ (by cases merge <;> decide)

theorem sourceCuts_length (merge : Bool) (n : ℕ) (banks : NamedBanks) :
    (sourceCuts merge n banks).length = banks.length+merge.toNat := by
  simp [sourceCuts, cutRows]

theorem sourceCuts_known (merge : Bool) (n : ℕ) (banks : NamedBanks) :
    (sourceCuts merge n banks).flatten ⊆ flatNames banks := by
  intro name member
  obtain ⟨cut, hc, hn⟩ := List.mem_flatten.mp member
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
  exact (List.mem_filter.mp hn).1

/-- The new stream consists of the spectator width, one extra bank
header, the cut bank, and the unchanged named banks. -/
def sourceNamedFrameAt (merge : Bool) (width spectators : Query) (banks : Transducer) : Transducer :=
  (((unaryStream spectators).append (unaryStream (.addLengths (emittedBankCount banks) oneValue))).append
    (sourceCutTable merge width banks)).append (bankPayload.comp banks)

theorem sourceNamedFrameAt_output (merge : Bool) (width spectators : Query) (banks : Transducer)
    (input : Input) (n m : ℕ) (values : NamedBanks)
    (exactWidth : width.eval input 0 = n) (exactSpectators : spectators.eval input 0 = m)
    (exactBanks : banks.output input = nestedNameTape values) :
    (sourceNamedFrameAt merge width spectators banks).output input =
      namedChainInput m (sourceCuts merge n values) values := by
  have one : oneValue.eval input 0 = 1 := by
    change 1 % (input.length + 2)^1 = 1
    rw [Nat.pow_one, Nat.mod_eq_of_lt (by omega : 1 < input.length+2)]
  simp only [sourceNamedFrameAt, Transducer.append_output, unaryStream_output, exactSpectators, Query.eval,
    emittedBankCount_eval banks input values exactBanks, one, sourceCutTable_output merge width banks
      input n values exactWidth exactBanks, Transducer.comp_output, exactBanks, bankPayload_output,
    Input.append_ofList, namedChainInput, putList, List.length_cons, List.flatMap_cons, List.append_assoc]

def sourceNamedFrame (width spectators : Query) (banks : Transducer) : Transducer :=
  sourceNamedFrameAt false width spectators banks

theorem sourceNamedFrame_output (width spectators : Query) (banks : Transducer)
    (input : Input) (n m : ℕ) (values : NamedBanks)
    (exactWidth : width.eval input 0 = n) (exactSpectators : spectators.eval input 0 = m)
    (exactBanks : banks.output input = nestedNameTape values) :
    (sourceNamedFrame width spectators banks).output input =
      namedChainInput m (sourceCuts false n values) values :=
  sourceNamedFrameAt_output false width spectators banks input n m values exactWidth exactSpectators exactBanks

def sourceTerminalSerializer (width spectators : Query) (banks : Transducer) : Transducer :=
  namedChainSerializer.comp (sourceNamedFrame width spectators banks)

theorem sourceTerminalSerializer_read (width spectators : Query) (banks : Transducer)
    (input : Input) (n m : ℕ) (values : NamedBanks)
    (exactWidth : width.eval input 0 = n) (exactSpectators : spectators.eval input 0 = m)
    (exactBanks : banks.output input = nestedNameTape values)
    (bound : values.length ≤ 4)
    (degree : ∀ bank ∈ values, ∀ term ∈ bank, (term : List ℕ).length ≤ 12) :
    let ss := namedSteps m (sourceCuts false n values) values
    CircuitCode.read ((sourceTerminalSerializer width spectators banks).output input).toList =
      some ⟨namedWidth m values+privateWidth ss, terminalChainProgram ss⟩ := by
  rw [sourceTerminalSerializer, Transducer.comp_output,
    sourceNamedFrame_output width spectators banks input n m values exactWidth exactSpectators exactBanks]
  exact namedChainSerializer_read m (sourceCuts false n values) values
    (sourceCuts_known false n values) (by simp [sourceCuts_length]) bound degree

/-- Source cuts computed on the injective namespace agree with the
symbolic manuscript cut predicate on every represented wire. -/
theorem cutNames_wireName {n : ℕ} (boundary : ℕ) (w : Seed.Wire n) (names : List (Seed.Wire n)) :
    wireName w ∈ cutNames n boundary (names.map wireName) ↔ w ∈ names ∧ Seed.cut boundary w = true := by
  simp only [cutNames, List.mem_filter, numericCut_wireName, List.mem_map]
  constructor
  · rintro ⟨⟨a, ha, he⟩, cut⟩
    exact ⟨wireName_injective he ▸ ha, cut⟩
  · rintro ⟨h, cut⟩
    exact ⟨⟨w,h,rfl⟩,cut⟩

/-- Read the source width from any valid native gate tape, without
requiring a canonical list of fanout targets. -/
theorem sourceWidth_accepted {bs : List Bool} {src : NumberedProgram}
    (ok : CircuitCode.read bs = some src) :
    logicalWidthQuery.eval (Input.ofList bs) 0 = src.1 := by
  cases hp : parse bs with
  | none => simp [CircuitCode.read,hp] at ok
  | some c =>
    cases hd : c.decode with
    | none => simp [CircuitCode.read,hp,hd] at ok
    | some p =>
      have same : ⟨c.width,p⟩ = src := by simpa [CircuitCode.read,hp,hd] using ok
      subst src
      rw [parse_consumes hp]
      exact readFirstUnary c.width (putList (putList putGate) c.clocks)

theorem sourceCuts_row (merge : Bool) (n : ℕ) (banks : NamedBanks)
    (i : Fin (banks.length + merge.toNat)) :
    (sourceCuts merge n banks)[i.val]'(by rw [sourceCuts_length]; exact i.isLt) =
      cutNames n ((if merge then 0 else 1) + i.val) (flatNames banks) := by
  simp only [sourceCuts, cutRows, List.getElem_map, List.getElem_range', Nat.one_mul]

/-- Membership in each generated cut on the support of a relayed bank
agrees with the original symbolic cut, even when the generator orders
the monomials differently. -/
theorem sourceCuts_relay_wire {n : ℕ} (S : Manuscript.Source n) (merge : Bool)
    (banks : NamedBanks) (width : banks.length = S.tDepth+1)
    (w : Seed.Wire n) (mem : wireName w ∈ flatNames banks) (i : Fin (banks.length+merge.toNat)) :
    wireName w ∈ (sourceCuts merge n banks)[i.val]'(by rw [sourceCuts_length]; exact i.isLt) ↔
      Manuscript.relayCut S ((if merge then 0 else 1)+i.val) w = true := by
  rw [sourceCuts_row]
  have inRange : (if merge then 0 else 1)+i.val ≤ S.tDepth+1 := by
    have h : i.val < banks.length + merge.toNat := i.isLt
    cases merge <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.toNat_true,
      Bool.toNat_false] at h ⊢ <;> omega
  simp [cutNames, mem, Manuscript.relayCut, inRange, numericCut_wireName]

/-- Apply the injective wire chart without changing row order. -/
def numericSeedBanks {n : ℕ} (banks : List (Bank.Poly (Seed.Wire n))) : NamedBanks :=
  banks.map (List.map (List.map wireName))

theorem flatNames_numericSeedBanks {n : ℕ} (banks : List (Bank.Poly (Seed.Wire n))) :
    flatNames (numericSeedBanks banks) = (banks.flatMap List.flatten).map wireName := by
  simp only [flatNames, numericSeedBanks, List.flatMap_map, List.map_flatMap, List.map_flatten]

/-- Numeric bank names for the original symbolic relay chain. -/
noncomputable def relayNamedBanks {n : ℕ} (S : Manuscript.Source n) : NamedBanks :=
  numericSeedBanks (Manuscript.relayChain S).banks

theorem relayNamedBanks_length {n : ℕ} (S : Manuscript.Source n) :
    (relayNamedBanks S).length = S.tDepth+1 := by
  exact (List.length_map ..).trans (Manuscript.relayed_blocks S)

theorem flatNames_relayNamedBanks {n : ℕ} (S : Manuscript.Source n) :
    flatNames (relayNamedBanks S) =
      ((Manuscript.relayChain S).banks.flatMap List.flatten).map wireName :=
  flatNames_numericSeedBanks _

theorem relayNamedBanks_wire_mem {n : ℕ} (S : Manuscript.Source n) (w : Seed.Wire n) :
    wireName w ∈ flatNames (relayNamedBanks S) ↔ w ∈ (Manuscript.relayChain S).wires := by
  let raw : List (Bank.Poly (Seed.Wire n)) := (Manuscript.relayChain S).banks
  have same : flatNames (relayNamedBanks S) = (raw.flatMap List.flatten).map wireName :=
    flatNames_relayNamedBanks S
  change wireName w ∈ flatNames (relayNamedBanks S) ↔ w ∈ (raw.flatMap List.flatten).toFinset
  rw [same, List.mem_map, List.mem_toFinset]
  constructor
  · rintro ⟨a, ha, h⟩
    exact wireName_injective h ▸ ha
  · exact fun h => ⟨w,h,rfl⟩

/-- The relay's outgoing cuts, and the merge input's additional initial
cut, have the exact support of the corresponding symbolic boundary. -/
theorem relayNamedCut_wire_mem {n : ℕ} (S : Manuscript.Source n) (merge : Bool) (w : Seed.Wire n)
    (i : Fin ((relayNamedBanks S).length+merge.toNat)) :
    wireName w ∈ (sourceCuts merge n (relayNamedBanks S))[i.val]'(by rw [sourceCuts_length]; exact i.isLt) ↔
      w ∈ (Manuscript.relayChain S).wires ∧
        Manuscript.relayCut S ((if merge then 0 else 1)+i.val) w = true := by
  constructor
  · intro mem
    have known : wireName w ∈ flatNames (relayNamedBanks S) := sourceCuts_known merge n _
      (List.mem_flatten.mpr ⟨_, List.getElem_mem _, mem⟩)
    exact ⟨(relayNamedBanks_wire_mem S w).mp known,
      (sourceCuts_relay_wire S merge _ (relayNamedBanks_length S) w known i).mp mem⟩
  · rintro ⟨wire, cut⟩
    exact (sourceCuts_relay_wire S merge _ (relayNamedBanks_length S) w
      ((relayNamedBanks_wire_mem S w).mpr wire) i).mpr cut

private theorem forall₂_perm_flatten {α : Type} {left right : List (Bank.Poly α)}
    (rows : List.Forall₂ List.Perm left right) :
    (left.flatMap List.flatten).Perm (right.flatMap List.flatten) := by
  induction rows with
  | nil => rfl
  | cons head _ ih =>
    simp only [List.flatMap_cons]
    exact head.flatten.append ih

/-- Permuting the monomials within each bank leaves the cut support
unchanged. The framed generator still uses its own exact bank order. -/
theorem sourceCuts_relay_perm {n : ℕ} (S : Manuscript.Source n) (merge : Bool)
    (raw : List (Bank.Poly (Seed.Wire n)))
    (related : List.Forall₂ List.Perm raw (Manuscript.relayChain S).banks)
    (w : Seed.Wire n) (i : Fin ((numericSeedBanks raw).length+merge.toNat)) :
    wireName w ∈ (sourceCuts merge n (numericSeedBanks raw))[i.val]'(by
        rw [sourceCuts_length]; exact i.isLt) ↔
      w ∈ (Manuscript.relayChain S).wires ∧
        Manuscript.relayCut S ((if merge then 0 else 1)+i.val) w = true := by
  let actual : List (Bank.Poly (Seed.Wire n)) := (Manuscript.relayChain S).banks
  have h : List.Forall₂ List.Perm raw actual := related
  have paths : (flatNames (numericSeedBanks raw)).Perm (flatNames (relayNamedBanks S)) := by
    change (flatNames (numericSeedBanks raw)).Perm (flatNames (numericSeedBanks actual))
    rw [flatNames_numericSeedBanks, flatNames_numericSeedBanks]
    exact (forall₂_perm_flatten h).map wireName
  have support : wireName w ∈ flatNames (numericSeedBanks raw) ↔
      w ∈ (Manuscript.relayChain S).wires :=
    paths.mem_iff.trans (relayNamedBanks_wire_mem S w)
  have count : (numericSeedBanks raw).length = S.tDepth+1 := by
    rw [numericSeedBanks, List.length_map, h.length_eq]
    exact Manuscript.relayed_blocks S
  constructor
  · intro mem
    have known : wireName w ∈ flatNames (numericSeedBanks raw) := sourceCuts_known merge n _
      (List.mem_flatten.mpr ⟨_, List.getElem_mem _, mem⟩)
    exact ⟨support.mp known, (sourceCuts_relay_wire S merge _ count w known i).mp mem⟩
  · rintro ⟨hw, cut⟩
    exact (sourceCuts_relay_wire S merge _ count w (support.mpr hw) i).mpr cut

theorem sourceNamedFrame_workspace (width spectators : Query) (banks : Transducer) :
    ∃ c : ℕ, ∀ size, (sourceNamedFrame width spectators banks).workspaceBits size ≤
      c*Nat.clog 2 (size+2) := ⟨_, (sourceNamedFrame width spectators banks).workspaceBits_le⟩

end DepthReduction.Uniform.TerminalSourceNamedFrame

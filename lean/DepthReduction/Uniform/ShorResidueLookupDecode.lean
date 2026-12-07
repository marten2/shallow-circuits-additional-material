module

public import DepthReduction.Uniform.ShorResidueLookupRows

/-! # Exact physical decoding of the residue lookup clocks -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit CircuitCode ShorUniform ShorWeightedCopy ShorParityEmit ShorCountTree
open ShorIntervalSource ShorWideCorrectionTape Exact.ShorModExp TerminalSeedSerialize
open Manuscript.Pair (placeProg)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

noncomputable section

abbrev lookupKinds : List LookupClock := [.mask,.hadamards,.gather,.hadamards,.mask]

def lookupSiteRow (src : Source) (kind : LookupClock) (site : ℕ) : List GateCode :=
  (List.range (siteGateCount src kind)).map (lookupGateSpec src kind site)

private theorem rootRow_eq (src : Source) (i : ℕ) :
    lookupSiteRow src .flagCopy i = (flagCopyCode src).clocks.headD [] := by
  rw [lookupSiteRow,siteGateCount,← List.map_coe_finRange_eq_range]
  simp only [flagCopyCode,layerCode,List.headD_cons,rowRecords,List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_def,lookupGateSpec,show LookupClock.flagCopy ≠ .hadamards by decide,ite_false,
    gateControl,gateTargetCount,WeightRecord.gate,gateCode,List.range'_eq_map_range]
  rfl

private theorem maskRow_eq (src : Source) (i : SiteIndex src) :
    lookupSiteRow src .mask i.val = (lookupMaskCode src i).clocks.headD [] := by
  rw [lookupSiteRow,siteGateCount,← List.map_coe_finRange_eq_range]
  simp only [lookupMaskCode,layerCode,List.headD_cons,rowRecords,List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_def,lookupGateSpec,show LookupClock.mask ≠ .hadamards by decide,ite_false,gateControl,
    gateTargetCount,WeightRecord.gate,gateCode,List.range'_eq_map_range,lookupMask,Nat.mul_one]
  rfl

theorem residueLookupCode_rows (src : Source) (i : SiteIndex src) :
    (residueLookupCode src i).clocks = lookupKinds.map (fun kind => lookupSiteRow src kind i.val) := by
  have mask := maskRow_eq src i
  change lookupSiteRow src .mask i.val = _ at mask
  have hd : lookupSiteRow src .hadamards i.val =
      (List.range (lookupCells src+lookupColumns src)).map (fun q => GateCode.H (lookupCells src+q)) := by rfl
  have gather : lookupSiteRow src .gather i.val = (List.range (lookupColumns src)).map (fun q =>
      GateCode.fanout (lookupCells src+lookupCells src+q)
        ((List.range (lookupRows src)).map (fun r => lookupCells src+lookupColumns src*r+q))) := by rfl
  have raw : (lookupMaskCode src i).clocks = [lookupSiteRow src .mask i.val] := by
    simp only [lookupMaskCode,layerCode,List.headD_cons] at mask
    rw [mask]
    rfl
  change (lookupMaskCode src i).clocks ++
    (schedule (lookupCells src) (lookupRows src) (lookupColumns src)).clocks ++
    (lookupMaskCode src i).clocks = _
  rw [raw]
  change [lookupSiteRow src .mask i.val,_,_,_,lookupSiteRow src .mask i.val] = _
  change [lookupSiteRow src .mask i.val,_,_,_,lookupSiteRow src .mask i.val] =
    [lookupSiteRow src .mask i.val,lookupSiteRow src .hadamards i.val,lookupSiteRow src .gather i.val,
      lookupSiteRow src .hadamards i.val,lookupSiteRow src .mask i.val]
  rw [hd,gather]

private theorem range_blocks (m n : ℕ) :
    List.range (m*n) = (List.range m).flatMap (fun i => (List.range n).map (i*n+·)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,List.range_add,ih,List.range_succ,List.flatMap_append]
    simp

theorem placedLookupRows_sites (src : Source) (kind : LookupClock) :
    placedLookupRows src kind = (List.finRange (oddBankSize src.crtBound)).flatMap (fun i =>
      (lookupSiteRow src kind i.val).map (GateCode.mapWires (siteBankAddress src i.val ∘ rowPort src kind))) := by
  rw [placedLookupRows,range_blocks,List.map_flatMap,← List.map_coe_finRange_eq_range (n := oddBankSize src.crtBound),List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  simp only [List.map_map,Function.comp_def,lookupSiteRow]
  apply List.map_congr_left
  intro j hj
  have inJ := List.mem_range.mp hj
  have div : (i.val*siteGateCount src kind+j)/siteGateCount src kind = i.val := by
    rw [Nat.mul_comm i.val,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt inJ,Nat.zero_add]
  have mod : (i.val*siteGateCount src kind+j)%siteGateCount src kind = j := by
    rw [Nat.mul_comm i.val,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt inJ]
  rw [div,mod]

/-- The locally placed clock is numbered by the same chart as the rest
of the CRT residue computation. -/
def siteLookupPlaced (src : Source) (i : SiteIndex src) : Circuit.Program (Fin (residueNumberedWidth src)) :=
  (residueLookupProgram src i).map (Layer.rename (bankLookupPlace src i))

private theorem siteLookupPlaced_decode (src : Source) (i : SiteIndex src) :
    let addr := siteBankAddress src i.val ∘ lookupPort src
    ((residueLookupCode src i).clocks.map (List.map (GateCode.mapWires addr))).mapM
      (decodeClock (residueNumberedWidth src)) = some (siteLookupPlaced src i) :=
  clocks_decode_rename (bankLookupPlace src i) (siteBankAddress src i.val ∘ lookupPort src)
    (fun q => (bankLookupPlace_number src i q).symm) (residueLookupCode src i).clocks
    (residueLookupProgram src i) (residueLookupCode_decode src i)

theorem siteLookupPlaced_length (src : Source) (i : SiteIndex src) : (siteLookupPlaced src i).length = 5 := by
  rw [siteLookupPlaced,List.length_map]
  exact (emitResidueLookup_roundtrip src i).2.1

private theorem mapOptionAt {A B : Type} (f : A → Option B) (xs : List A) (ys : List B)
    (ok : xs.mapM f = some ys) (i : ℕ) : xs[i]?.bind f = ys[i]? := by
  induction xs generalizing ys i with
  | nil => simp at ok; subst ys; simp
  | cons x xs ih =>
    cases step : f x with
    | none => simp [List.mapM_cons,step] at ok
    | some y =>
      cases rest : xs.mapM f with
      | none => simp [List.mapM_cons,step,rest] at ok
      | some zs =>
        simp [List.mapM_cons,step,rest] at ok
        subst ys
        cases i with
        | zero => simpa using step
        | succ i => exact ih zs rest i

private theorem lookupRow_decode (src : Source) (i : SiteIndex src) (tick : Fin 5) :
    let kind := lookupKinds[tick.val]
    let l := (siteLookupPlaced src i)[tick.val]'(by rw [siteLookupPlaced_length]; exact tick.isLt)
    let raw := (lookupSiteRow src kind i.val).map (GateCode.mapWires (siteBankAddress src i.val ∘ rowPort src kind))
    decodeClock (residueNumberedWidth src) raw = some l := by
  have got := siteLookupPlaced_decode src i
  rw [residueLookupCode_rows] at got
  have charts := mapOptionAt _ _ _ got tick.val
  have kr : tick.val < lookupKinds.length := tick.isLt
  have own : lookupKinds[tick.val] ≠ .flagCopy := by fin_cases tick <;> simp [lookupKinds]
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem kr,Option.map_some,Option.map_some,
    Option.bind_some,List.getElem?_eq_getElem (by rw [siteLookupPlaced_length]; exact tick.isLt)] at charts
  have addr : rowPort src lookupKinds[tick.val] = lookupPort src := by
    funext w
    change (if lookupKinds[tick.val] = .flagCopy then flagCopyPort src w else lookupPort src w) = _
    rw [ite_eq_right own]
  change decodeClock (residueNumberedWidth src) ((lookupSiteRow src lookupKinds[tick.val] i.val).map
    (GateCode.mapWires (siteBankAddress src i.val ∘ rowPort src lookupKinds[tick.val]))) =
      some ((siteLookupPlaced src i)[tick.val]'(by rw [siteLookupPlaced_length]; exact tick.isLt))
  rw [addr]
  exact charts

private theorem decodeClock_gates {n : ℕ} (raw : List GateCode) (l : Layer (Fin n))
    (ok : decodeClock n raw = some l) : raw.mapM (GateCode.decode n) = some l.gates := by
  cases h : raw.mapM (GateCode.decode n) with
  | none => simp [decodeClock,h] at ok
  | some gs =>
    unfold decodeClock at ok
    rw [h] at ok
    change (if h : gs.Pairwise (fun a b => Disjoint a.support b.support)
      then some (⟨gs,h⟩ : Layer (Fin n)) else none) = some l at ok
    split at ok
    · exact congrArg (fun l : Layer _ => some l.gates) (Option.some.inj ok)
    · contradiction

private theorem lookupSupport (src : Source) (i : SiteIndex src) (tick : Fin 5) :
    let l := (siteLookupPlaced src i)[tick.val]'(by rw [siteLookupPlaced_length]; exact tick.isLt)
    ∀ g ∈ l.gates, ∀ q ∈ g.support, q ∈ Set.range (bankSitePorts src i) := by
  have p := siteLookupPlaced_length src i
  have fit : tick.val < (residueLookupProgram src i).length := by
    simpa [siteLookupPlaced] using (show tick.val < (siteLookupPlaced src i).length from p.symm ▸ tick.isLt)
  have fit' : tick.val < ((residueLookupProgram src i).map (Layer.rename (bankLookupPlace src i))).length := by
    rw [List.length_map]; exact fit
  change ∀ g ∈ (((residueLookupProgram src i).map (Layer.rename (bankLookupPlace src i)))[tick.val]'fit').gates,
    ∀ q ∈ g.support, q ∈ Set.range (bankSitePorts src i)
  simp only [List.getElem_map,Layer.rename]
  intro g gin q qin
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp gin
  rw [Gate.support_rename] at qin
  obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp qin
  exact ⟨siteLookupPorts src ((layout (lookupCells src) (lookupRows src) (lookupColumns src)).symm v),rfl⟩

private def joinBankLayer (src : Source) (siteLayer : SiteIndex src → Layer (Fin (residueNumberedWidth src)))
    (support : ∀ i g, g ∈ (siteLayer i).gates → ∀ w ∈ g.support, w ∈ Set.range (bankSitePorts src i)) :
    Layer (Fin (residueNumberedWidth src)) :=
  ⟨(List.finRange _).flatMap (fun i => (siteLayer i).gates),by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => (siteLayer i).disjoint, (List.nodup_finRange _).imp ?_⟩
    intro i j apart g hg h hh
    apply Finset.disjoint_left.mpr
    intro w gw hw
    obtain ⟨a,ea⟩ := support i g hg w gw
    obtain ⟨b,eb⟩ := support j h hh w hw
    have e : bankPlace src ⟨i,a⟩ = bankPlace src ⟨j,b⟩ :=
      (residueBankNumbering src).injective (ea.trans eb.symm)
    exact apart (congrArg Sigma.fst ((bankPlace src).injective e))⟩

private theorem joinBankDecode (src : Source) (kind : LookupClock)
    (siteLayer : SiteIndex src → Layer (Fin (residueNumberedWidth src)))
    (support : ∀ i g, g ∈ (siteLayer i).gates → ∀ w ∈ g.support, w ∈ Set.range (bankSitePorts src i))
    (each : ∀ i : SiteIndex src,
      decodeClock (residueNumberedWidth src)
        ((lookupSiteRow src kind i.val).map (GateCode.mapWires (siteBankAddress src i.val ∘ rowPort src kind))) =
          some (siteLayer i)) :
    decodeClock (residueNumberedWidth src) (placedLookupRows src kind) =
      some (joinBankLayer src siteLayer support) := by
  have many (sites : List (SiteIndex src)) :
      ((sites.flatMap (fun i => (lookupSiteRow src kind i.val).map
        (GateCode.mapWires (siteBankAddress src i.val ∘ rowPort src kind)))).mapM
          (GateCode.decode (residueNumberedWidth src))) = some (sites.flatMap (fun i => (siteLayer i).gates)) := by
    induction sites with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.mapM_append,decodeClock_gates _ _ (each i),ih]
      rfl
  rw [placedLookupRows_sites,decodeClock,many]
  change (if h : (joinBankLayer src siteLayer support).gates.Pairwise (fun g h => Disjoint g.support h.support)
    then some (⟨_,h⟩ : Layer (Fin (residueNumberedWidth src))) else none) = _
  rw [dite_eq_left (joinBankLayer src siteLayer support).disjoint]

/-- One complete parallel lookup step, with sorted sites in its gate list. -/
@[no_expose] def bankLookupLayer (src : Source) (tick : Fin 5) : Layer (Fin (residueNumberedWidth src)) :=
  joinBankLayer src (fun i => (siteLookupPlaced src i)[tick.val]'(by rw [siteLookupPlaced_length]; exact tick.isLt))
    (fun i => lookupSupport src i tick)

theorem bankLookupLayer_decode (src : Source) (tick : Fin 5) :
    decodeClock (residueNumberedWidth src) (placedLookupRows src lookupKinds[tick.val]) =
      some (bankLookupLayer src tick) :=
  joinBankDecode src _ _ _ (fun i => lookupRow_decode src i tick)

/-- Complete five-tick parallel lookup, with no wire changes outside
its phase-exact constituent sites. -/
def bankLookupProgram (src : Source) : Circuit.Program (Fin (residueNumberedWidth src)) :=
  List.ofFn (bankLookupLayer src)

@[no_expose] def emitBankLookup : Transducer :=
  (emitUnary sourceResidueBankWidth).append ((emitUnary (smallQuery 5)).append
    ((emitLookupRow .mask).append ((emitLookupRow .hadamards).append
      ((emitLookupRow .gather).append ((emitLookupRow .hadamards).append (emitLookupRow .mask))))))

theorem emitBankLookup_output (src : Source) :
    (emitBankLookup.output src.tape) = Input.ofList
      ((⟨residueNumberedWidth src,lookupKinds.map (placedLookupRows src)⟩ : CircuitCode).bits) := by
  simp only [emitBankLookup,Transducer.append_output,emitUnary_output,residueNumberedWidth_eval,
    smallQuery_eval,emitLookupRow_output,Input.append_ofList,CircuitCode.bits,putList,lookupKinds,
    List.map_cons,List.map_nil,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc]

private theorem mapSuccess {A B I : Type} (f : A → Option B) (a : I → A) (b : I → B)
    (ok : ∀ i, f (a i) = some (b i)) (is : List I) :
    (is.map a).mapM f = some (is.map b) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [List.mapM_cons,ok i,ih]

theorem emitBankLookup_decode (src : Source) :
    read (emitBankLookup.output src.tape).toList = some ⟨residueNumberedWidth src,bankLookupProgram src⟩ := by
  rw [emitBankLookup_output,Input.toList_ofList,read_bits]
  have rows : lookupKinds.map (placedLookupRows src) =
      List.ofFn (fun tick : Fin 5 => placedLookupRows src lookupKinds[tick.val]) := by
    apply List.ext_getElem <;> simp
  have run := mapSuccess (decodeClock (residueNumberedWidth src))
    (fun tick : Fin 5 => placedLookupRows src lookupKinds[tick.val]) (bankLookupLayer src)
    (bankLookupLayer_decode src) (List.finRange 5)
  change Option.map (@Sigma.mk Nat (fun w => Program (Fin w)) (residueNumberedWidth src))
    ((lookupKinds.map (placedLookupRows src)).mapM (decodeClock (residueNumberedWidth src))) = _
  rw [rows,List.ofFn_eq_map,run]
  rfl

private def placedSiteFlagLayer (src : Source) (i : SiteIndex src) : Layer (Fin (residueNumberedWidth src)) :=
  (orderedSiteFlagLayer src).rename (bankSitePorts src i)

private theorem rootRow_decode (src : Source) (i : SiteIndex src) :
    decodeClock (residueNumberedWidth src)
      ((lookupSiteRow src .flagCopy i.val).map (GateCode.mapWires (siteBankAddress src i.val ∘ rowPort src .flagCopy))) =
        some (placedSiteFlagLayer src i) := by
  let e : Fin (lookupRows src) ⊕ Fin (lookupCells src) ≃ Fin (flagCopyWidth src) := finSumFinEquiv
  have p := clocks_decode_rename (bankFlagCopyPlace src i) (siteBankAddress src i.val ∘ flagCopyPort src)
    (fun q => (bankFlagCopyPlace_number src i q).symm) (flagCopyCode src).clocks
    [(orderedFlagLayer src).rename e.toEmbedding] (flagCopyCode_decode_layer src)
  have rows : (flagCopyCode src).clocks = [lookupSiteRow src .flagCopy i.val] := by
    have same := rootRow_eq src i.val
    simp only [flagCopyCode,layerCode,List.headD_cons] at same
    rw [same]
    rfl
  have layerEq : ((orderedFlagLayer src).rename e.toEmbedding).rename (bankFlagCopyPlace src i) =
      placedSiteFlagLayer src i := by
    rw [Manuscript.Pair.layer_rename_rename,placedSiteFlagLayer,orderedSiteFlagLayer,Manuscript.Pair.layer_rename_rename]
    congr 1
    apply Function.Embedding.ext
    intro q
    change bankSitePorts src i (siteBroadcastPorts src (e.symm (e q))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [rows] at p
  simp only [List.map_cons,List.map_nil,layerEq] at p
  have atZero := mapOptionAt _ _ _ p 0
  have addr : rowPort src .flagCopy = flagCopyPort src := by funext w; simp [rowPort]
  rw [addr]
  simpa only [List.getElem?_cons_zero,Option.bind_some] using atZero

private theorem rootSupport (src : Source) (i : SiteIndex src) (g : Gate (Fin (residueNumberedWidth src)))
    (hg : g ∈ (placedSiteFlagLayer src i).gates) (q : Fin (residueNumberedWidth src)) (hq : q ∈ g.support) :
    q ∈ Set.range (bankSitePorts src i) := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
  rw [Gate.support_rename] at hq
  obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hq
  exact ⟨v,rfl⟩

/-- Root flags are broadcast onto the lookup cell matrix in one clock. -/
@[no_expose] def bankFlagBroadcastLayer (src : Source) : Layer (Fin (residueNumberedWidth src)) :=
  joinBankLayer src (placedSiteFlagLayer src) (rootSupport src)

theorem bankFlagBroadcastLayer_decode (src : Source) :
    decodeClock (residueNumberedWidth src) (placedLookupRows src .flagCopy) = some (bankFlagBroadcastLayer src) :=
  joinBankDecode src .flagCopy (placedSiteFlagLayer src) (rootSupport src) (rootRow_decode src)

@[no_expose] def emitBankFlagBroadcast : Transducer :=
  (emitUnary sourceResidueBankWidth).append ((emitUnary (smallQuery 1)).append (emitLookupRow .flagCopy))

theorem emitBankFlagBroadcast_output (src : Source) :
    emitBankFlagBroadcast.output src.tape = Input.ofList
      ((⟨residueNumberedWidth src,[placedLookupRows src .flagCopy]⟩ : CircuitCode).bits) := by
  simp only [emitBankFlagBroadcast,Transducer.append_output,emitUnary_output,residueNumberedWidth_eval,
    smallQuery_eval,emitLookupRow_output,Input.append_ofList,CircuitCode.bits,putList,
    List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem emitBankFlagBroadcast_decode (src : Source) :
    read (emitBankFlagBroadcast.output src.tape).toList = some ⟨residueNumberedWidth src,[bankFlagBroadcastLayer src]⟩ := by
  rw [emitBankFlagBroadcast_output,Input.toList_ofList,read_bits]
  simp [CircuitCode.decode,List.mapM_cons,bankFlagBroadcastLayer_decode src]

/-- The gate list at one bank tick is the ordered concatenation of the
locally placed site lookup gate lists. -/
theorem bankLookupLayer_gates (src : Source) (tick : Fin 5) :
    (bankLookupLayer src tick).gates = (List.finRange _).flatMap (fun i =>
      ((siteLookupPlaced src i)[tick.val]'(by rw [siteLookupPlaced_length]; exact tick.isLt)).gates) := by
  rw [bankLookupLayer]
  rfl

/-- The flag-copy clock uses the same sorted layout as the lookup. -/
theorem bankFlagBroadcastLayer_gates (src : Source) :
    (bankFlagBroadcastLayer src).gates = (List.finRange _).flatMap (fun i =>
      ((orderedSiteFlagLayer src).rename (bankSitePorts src i)).gates) := by
  rw [bankFlagBroadcastLayer]
  rfl

end
end DepthReduction.Uniform.ShorResidueSource

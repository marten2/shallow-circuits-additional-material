module

public import DepthReduction.Uniform.ShorResidueTreeTraversal
public import DepthReduction.Uniform.ShorIntervalTreeFrame

/-! # The common physical traversal of the residue count trees -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open Circuit CircuitCode ShorCountTree ShorUniform Exact.ShorModExp ShorIntervalTreeClock
open Manuscript.Pair (gate_rename_rename)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

noncomputable section

def numberedTreeEmbedding (src : Source) :
    (Σ _ : SiteIndex src, Wires (siteHeight src)) ↪ Fin (residueNumberedWidth src) :=
  ⟨fun ⟨i,q⟩ => residueBankNumbering src (bankPlace src ⟨i,siteTreePorts src q⟩), by
    rintro ⟨i,q⟩ ⟨j,r⟩ eq
    have same := (bankPlace src).injective ((residueBankNumbering src).injective eq)
    have h := congrArg Sigma.fst same
    cases h
    exact congrArg (Sigma.mk i) ((siteTreePorts src).injective (congrArg (fun z : (Σ _ : SiteIndex src, SiteFrame src) => z.2) same))⟩

def localTreePass (up : Bool) (h : ℕ) : Program (Wires h) :=
  if up then emittedCountUp h else emittedCountDown h

def bankTreePass (src : Source) (up : Bool) : Program (Fin (residueNumberedWidth src)) :=
  FamilyPreparation.program (fun _ => Wires (siteHeight src)) (numberedTreeEmbedding src) (List.finRange _)
    (List.nodup_finRange _) (fun _ => localTreePass up (siteHeight src))

theorem bankTreePass_gates (src : Source) (up : Bool) (j : ℕ) :
    gates (bankTreePass src up) j = (List.finRange (oddBankSize src.crtBound)).flatMap (fun i =>
      (gates (localTreePass up (siteHeight src)) j).map (Gate.rename (portEmbedding (numberedTreeEmbedding src) i))) :=
  family_gates _ _ _ _ _

private theorem oddSites (src : Source) : 0 < oddBankSize src.crtBound := by
  apply Fintype.card_pos_iff.mpr
  refine ⟨⟨3,?_⟩⟩
  have K : 3 ≤ src.crtBound := by dsimp [Source.crtBound]; omega
  simp [Nat.mem_primesLE,Nat.prime_three,K]

private theorem togetherDepth {I W : Type} [DecidableEq W] (p : Program W) (sites : List I) (hn : sites ≠ []) :
    depth (FamilyPreparation.runTogether (fun _ => W) (fun _ => p) sites) = depth p := by
  cases sites with
  | nil => exact False.elim (hn rfl)
  | cons i sites =>
    rw [FamilyPreparation.runTogether,parallel_depth]
    exact max_eq_left (FamilyPreparation.runTogether_depth _ _ _ _ (fun _ _ => le_rfl))

theorem bankTreePass_depth (src : Source) (up : Bool) :
    depth (bankTreePass src up) = 13*siteHeight src+leafClockCount up := by
  classical
  unfold bankTreePass FamilyPreparation.program
  have len : (List.finRange (oddBankSize src.crtBound)) ≠ [] := by
    intro h
    have eq := congrArg List.length h
    simp at eq
    have p := oddSites src
    omega
  change (List.map _ _).length = _
  rw [List.length_map]
  change depth (parallel _ []) = _
  rw [parallel_depth]
  rw [show depth ([] : Program (FamilyPreparation.Unused (fun _ => Wires (siteHeight src))
    (numberedTreeEmbedding src) (List.finRange _) (List.nodup_finRange _))) = 0 from rfl,Nat.max_zero]
  rw [togetherDepth _ _ len]
  cases up
  · rw [localTreePass,ite_eq_right (by decide : (false:Bool) ≠ true),emittedCountDown_length]
    simp [leafClockCount,leafCodeSpec,encode,List.length_map,emittedCountDown_zero,depth,Nat.add_comm]
  · rw [localTreePass,ite_eq_left rfl,emittedCountUp_length]
    simp [leafClockCount,leafCodeSpec,encode,List.length_map,emittedCountUp_zero,depth,Nat.add_comm]

/-- Every arithmetic address names the same physical port as the
original injection from the typed local merge node. -/
def bankNodePlacement (src : Source) (d p : ℕ) (eq : (d+1)+p = siteHeight src)
    (site : SiteIndex src) (j : ℕ) :
      Fin (ShorCountCombine.phaseWidth (size d) (size d)) ↪ Fin (residueNumberedWidth src) :=
  (emittedNodePort d).trans ((subtreePort (d+1) p j).trans
    ((Equiv.cast (congrArg Wires eq)).toEmbedding.trans (portEmbedding (numberedTreeEmbedding src) site)))

theorem bankNodePlacement_val (src : Source) (d p : ℕ) (eq : (d+1)+p = siteHeight src)
    (site : SiteIndex src) (j : ℕ) (q : Fin (ShorCountCombine.phaseWidth (size d) (size d))) :
    (bankNodePlacement src d p eq site j q).val =
      siteBankAddress src site.val (src.exponentWidth+lookupColumns src+(subtreeBase (d+1) p j+nodeOffset d q.val)) := by
  let tree := subtreePort (d+1) p j (emittedNodePort d q)
  let transported : Wires (siteHeight src) := cast (congrArg Wires eq) tree
  change (residueBankNumbering src (bankPlace src ⟨site,siteTreePorts src transported⟩)).val = _
  rw [siteBankAddress_number]
  change siteBankAddress src site.val (src.exponentWidth+lookupColumns src+
    (numbering (siteHeight src) transported).val) = _
  rw [numbering_cast _ _ eq tree,placedNode_number]

private theorem range_blocks (m n : ℕ) :
    List.range (m*n) = (List.range m).flatMap (fun i => (List.range n).map (i*n+·)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,List.range_add,ih,List.range_succ,List.flatMap_append]; simp

private theorem divmod (base slot i : ℕ) (fit : i < base) :
    (slot*base+i)/base = slot ∧ (slot*base+i)%base = i := by
  rw [Nat.mul_comm slot base,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega : 0 < base),
    Nat.div_eq_of_lt fit,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fit]
  exact ⟨rfl,rfl⟩

private theorem encodedClockElems {n : ℕ} (p : Program (Fin n)) (r : Fin (encode p).clocks.length) :
    (encode p).clocks[r.val] = (gates p r.val).map GateCode.encode := by
  have fit : r.val < p.length := by simpa [encode] using r.isLt
  simp only [encode,List.getElem_map,gates,List.getElem?_eq_getElem fit,Option.getD_some]

private theorem mapMReplicas {A : Type} {v : ℕ} (is : List A) (raw : A → List GateCode)
    (native : A → List (Gate (Fin v)))
    (decode : ∀ i ∈ is, (raw i).mapM (GateCode.decode v) = some (native i)) :
    (is.flatMap raw).mapM (GateCode.decode v) = some (is.flatMap native) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.mapM_append,decode i (by simp),
      ih (fun j hj => decode j (by simp [hj]))]
    rfl

/-- Deleting the raw encoding of each relocated copy recovers the ordered
native-gate list on the same pair of site and subtree indices. -/
private theorem repeatedRow_decode {w v s c : ℕ} (row : List (Gate (Fin w)))
    (addr : ℕ → ℕ → ℕ → ℕ) (port : Fin s → ℕ → Fin w ↪ Fin v)
    (valid : ∀ i j q, addr i.val j q.val = (port i j q).val) :
    let localRow := row.map GateCode.encode
    ((List.range (s*c*localRow.length)).map (fun q =>
      (localRow[q%localRow.length]?.getD (.H 0)).mapWires (addr (q/localRow.length/c) (q/localRow.length%c)))).mapM
      (GateCode.decode v) = some ((List.finRange s).flatMap (fun i => (List.range c).flatMap (fun j =>
        row.map (Gate.rename (port i j))))) := by
  let raw := row.map GateCode.encode
  have len : raw.length = row.length := List.length_map _
  have split : (List.range (s*c*raw.length)).map (fun q =>
      (raw[q%raw.length]?.getD (.H 0)).mapWires (addr (q/raw.length/c) (q/raw.length%c))) =
      (List.finRange s).flatMap (fun i => (List.range c).flatMap (fun j => raw.map (GateCode.mapWires (addr i.val j)))) := by
    rw [range_blocks (s*c) raw.length,range_blocks s c,List.map_flatMap,
      ← List.map_coe_finRange_eq_range (n:=s),List.flatMap_map,List.flatMap_assoc]
    apply List.flatMap_congr
    intro i _
    rw [List.flatMap_map]
    simp only [List.map_map,Function.comp_def]
    apply List.flatMap_congr
    intro j hj
    let j' := i.val*c+j
    obtain ⟨er,em⟩ := divmod c i.val j (List.mem_range.mp hj)
    rw [← List.map_coe_finRange_eq_range (n:=raw.length),List.map_map]
    have same : raw = (List.finRange raw.length).map (fun r => raw[r.val]) := by
      conv_lhs => rw [← List.ofFn_getElem (xs:=raw),List.ofFn_eq_map]
    conv_rhs => rw [same,List.map_map]
    apply List.map_congr_left
    intro k _
    obtain ⟨dr,dm⟩ := divmod raw.length j' k.val k.isLt
    change (raw[(j'*raw.length+k.val)%raw.length]?.getD (.H 0)).mapWires
      (addr ((j'*raw.length+k.val)/raw.length/c) ((j'*raw.length+k.val)/raw.length%c)) =
      raw[k.val].mapWires (addr i.val j)
    rw [dr,dm,show j'/c = i.val from er,show j'%c = j from em,List.getElem?_eq_getElem k.isLt,Option.getD_some]
  change ((List.range (s*c*raw.length)).map _).mapM _ = _
  rw [split]
  apply mapMReplicas
  intro i _
  apply mapMReplicas
  intro j _
  unfold raw
  rw [List.map_map,List.mapM_map]
  clear split len raw
  induction row with
  | nil => rfl
  | cons g row ih =>
    simp [GateCode.decode_mapWires_encode (addr i.val j) (port i j) (valid i j),ih]

private theorem castGates (up : Bool) (a b : ℕ) (eq : a = b) (tick : ℕ) :
    (gates (localTreePass up a) tick).map
      (Gate.rename ((Equiv.cast (congrArg Wires eq)).toEmbedding)) =
      gates (localTreePass up b) tick := by
  subst b
  change (gates (localTreePass up a) tick).map (Gate.rename (Function.Embedding.refl (Wires a))) = _
  have unit (g : Gate (Wires a)) : Gate.rename (Function.Embedding.refl (Wires a)) g = g := by
    cases g <;> first | rfl | (simp only [Gate.rename,Finset.map_refl]; rfl)
  rw [show Gate.rename (Function.Embedding.refl (Wires a)) = id from funext unit,List.map_id]

private theorem localMerged (src : Source) (up : Bool) (d p : ℕ)
    (eq : (d+1)+p = siteHeight src) (tick j : ℕ)
    (shape : gates (localTreePass up ((d+1)+p)) j =
      gates (spliceLevel (d+1) (emittedNodeStage d) p) tick)
    (site : SiteIndex src) :
    (gates (localTreePass up (siteHeight src)) j).map (Gate.rename (portEmbedding (numberedTreeEmbedding src) site)) =
      (List.range (2^p)).flatMap (fun q =>
        (gates (ShorCountCombine.numberedNode (size d) (size d)) tick).map
          (Gate.rename (bankNodePlacement src d p eq site q))) := by
  rw [← castGates up _ _ eq j,shape,spliceLevel_clock,List.map_map,List.map_flatMap]
  apply List.flatMap_congr
  intro q hq
  rw [emittedNodeStage_placed,rename_gates,List.map_map,List.map_map]
  apply List.map_congr_left
  intro g _
  simp only [Function.comp_def,gate_rename_rename,bankNodePlacement]

private theorem decodeMergeRow (src : Source) (up : Bool) (d p : ℕ)
    (eq : (d+1)+p = siteHeight src) (g : Fin (nodeCodeSpec d).clocks.length) (j : ℕ)
    (shape : gates (localTreePass up ((d+1)+p)) j =
      gates (spliceLevel (d+1) (emittedNodeStage d) p) g.val) :
    (placedNodeRows src d p g).mapM (GateCode.decode (residueNumberedWidth src)) =
      some (gates (bankTreePass src up) j) := by
  have raw : (nodeCodeSpec d).clocks[g.val] =
      (gates (ShorCountCombine.numberedNode (size d) (size d)) g.val).map GateCode.encode :=
    encodedClockElems _ g
  let addr := fun (i n q : ℕ) => siteBankAddress src i
    (src.exponentWidth+lookupColumns src+(subtreeBase (d+1) p n+nodeOffset d q))
  have decode := repeatedRow_decode (s:=oddBankSize src.crtBound) (c:=2^p)
    (gates (ShorCountCombine.numberedNode (size d) (size d)) g.val) addr
    (bankNodePlacement src d p eq) (fun i r q => (bankNodePlacement_val src d p eq i r q).symm)
  unfold placedNodeRows
  rw [raw,bankTreePass_gates]
  exact decode.trans (congrArg some (List.flatMap_congr (fun i _ => (localMerged src up d p eq _ j shape i).symm)))

private def leafPass (up : Bool) : Program (Wires 0) := localTreePass up 0

private def bankLeafPlacement (src : Source) (site : SiteIndex src) (j : ℕ) :
    Fin (physicalWidth 0) ↪ Fin (residueNumberedWidth src) :=
  (numbering 0).symm.toEmbedding.trans ((leafTreePort (siteHeight src) j).trans
    (portEmbedding (numberedTreeEmbedding src) site))

private theorem localLeafPlaced (src : Source) (up : Bool) (tick j : ℕ)
    (shape : gates (localTreePass up (0+siteHeight src)) j =
      gates (spliceLevel 0 (leafPass up) (siteHeight src)) tick)
    (site : SiteIndex src) :
    (gates (localTreePass up (siteHeight src)) j).map (Gate.rename (portEmbedding (numberedTreeEmbedding src) site)) =
      (List.range (size (siteHeight src))).flatMap (fun q =>
        (gates ((leafPass up).map (Layer.rename (numbering 0).toEmbedding)) tick).map
          (Gate.rename (bankLeafPlacement src site q))) := by
  rw [← castGates up _ _ (Nat.zero_add _) j,shape,spliceLevel_clock,List.map_map,List.map_flatMap,
    show List.range (size (siteHeight src)) = List.range (2^siteHeight src) from congrArg List.range (size_pow _)]
  apply List.flatMap_congr
  intro q hq
  rw [rename_gates,List.map_map,List.map_map]
  apply List.map_congr_left
  intro g hg
  have same : (numbering 0).toEmbedding.trans (numbering 0).symm.toEmbedding =
      Function.Embedding.refl (Wires 0) := by
    ext v
    change (numbering 0).symm ((numbering 0) v) = v
    exact Equiv.symm_apply_apply _ _
  simp only [Function.comp_def,gate_rename_rename,bankLeafPlacement,leafTreePort,
    ← Function.Embedding.trans_assoc,same,Function.Embedding.refl_trans]

private theorem decodeLeafRow (src : Source) (up : Bool) (r : Fin (leafCodeSpec up).clocks.length) (j : ℕ)
    (shape : gates (localTreePass up (0+siteHeight src)) j =
      gates (spliceLevel 0 (leafPass up) (siteHeight src)) r.val) :
    (placedLeafRows src up r).mapM (GateCode.decode (residueNumberedWidth src)) =
      some (gates (bankTreePass src up) j) := by
  have raw : (leafCodeSpec up).clocks[r.val] =
      (gates ((leafPass up).map (Layer.rename (numbering 0).toEmbedding)) r.val).map GateCode.encode :=
    encodedClockElems _ r
  have decode := repeatedRow_decode (s:=oddBankSize src.crtBound) (c:=size (siteHeight src))
    (gates ((leafPass up).map (Layer.rename (numbering 0).toEmbedding)) r.val)
    (leafBankAddress src) (bankLeafPlacement src) (fun i j q => leafBankAddress_typed src i j q)
  unfold placedLeafRows
  rw [raw,bankTreePass_gates]
  exact decode.trans (congrArg some (List.flatMap_congr (fun i _ => (localLeafPlaced src up _ _ shape i).symm)))

private theorem leafClockDepth (up : Bool) : leafClockCount up = depth (leafPass up) := by
  simp [leafClockCount,leafCodeSpec,leafPass,localTreePass,encode,depth,List.length_map]

private theorem mergeDepth (d : ℕ) : (nodeCodeSpec d).clocks.length = 13 := by
  simpa [nodeCodeSpec,encode,depth] using numberedNode_depth_exact (size d) (size d)

private theorem treeRowDecodes (src : Source) (up : Bool) (j : ℕ) (inside : j < residueTreeDepth src up) :
    (residueTreeRowAt src up j).mapM (GateCode.decode (residueNumberedWidth src)) =
      some (gates (bankTreePass src up) j) := by
  cases up with
  | true =>
    by_cases h : j < leafClockCount true
    · simp only [residueTreeRowAt,ite_true,dite_eq_left h]
      apply decodeLeafRow
      have h' : j < depth leafProgram := by
        simpa [leafClockDepth,leafPass,localTreePass,emittedCountUp_zero] using h
      simpa only [localTreePass,ite_true,leafPass,emittedCountUp_zero] using
        emittedCountUp_leafClock (siteHeight src) j h'
    · let off := j-leafClockCount true
      let d := off/13
      let p := siteHeight src-(d+1)
      have bound : off < 13*siteHeight src := by dsimp [residueTreeDepth,off] at *; omega
      have hd : d+1 ≤ siteHeight src :=
        (Nat.div_lt_iff_lt_mul (by decide : 0<13)).mpr (by simpa [Nat.mul_comm] using bound)
      have eq : d+1+p = siteHeight src := by dsimp [p]; omega
      have fit : off%13 < (nodeCodeSpec d).clocks.length := by rw [mergeDepth]; exact Nat.mod_lt off (by decide)
      simp only [residueTreeRowAt,ite_true,dite_eq_right h]
      have hfit : (j-leafClockCount true)%13 < (nodeCodeSpec ((j-leafClockCount true)/13)).clocks.length := fit
      rw [dite_eq_left hfit]
      apply decodeMergeRow src true d p eq
      have step : j = depth leafProgram+13*d+off%13 := by
        have hleaf : leafClockCount true = depth leafProgram := by
          simp [leafClockDepth,leafPass,localTreePass,emittedCountUp_zero]
        have ar := Nat.mod_add_div off 13
        dsimp [d,off] at *
        omega
      simp only [localTreePass,ite_true]
      change gates (emittedCountUp (d+1+p)) j = gates (spliceLevel (d+1) (emittedNodeStage d) p) (off%13)
      exact (congrArg (gates (emittedCountUp (d+1+p))) step).trans
        (emittedCountUp_mergeClock d p (off%13) (Nat.mod_lt _ (by decide)))
  | false =>
    by_cases h : j < 13*siteHeight src
    · let d := siteHeight src-1-j/13
      let p := siteHeight src-(d+1)
      have room : j/13 < siteHeight src :=
        (Nat.div_lt_iff_lt_mul (by decide : 0<13)).mpr (by simpa [Nat.mul_comm] using h)
      have eq : d+1+p = siteHeight src := by dsimp [d,p]; omega
      have fit : j%13 < (nodeCodeSpec d).clocks.length := by rw [mergeDepth]; exact Nat.mod_lt j (by decide)
      simp only [residueTreeRowAt,Bool.false_eq_true,ite_false,ite_eq_left h]
      have hfit : j%13 < (nodeCodeSpec (siteHeight src-1-j/13)).clocks.length := fit
      rw [dite_eq_left hfit]
      apply decodeMergeRow src false d p eq
      have step : j = 13*p+j%13 := by
        have ar := Nat.mod_add_div j 13
        dsimp [d,p] at *
        omega
      simp only [localTreePass,Bool.false_eq_true,ite_false]
      change gates (emittedCountDown (d+1+p)) j = gates (spliceLevel (d+1) (emittedNodeStage d) p) (j%13)
      exact (congrArg (gates (emittedCountDown (d+1+p))) step).trans
        (emittedCountDown_mergeClock d p (j%13) (Nat.mod_lt _ (by decide)))
    · have hl : j-13*siteHeight src < leafClockCount false := by dsimp [residueTreeDepth] at inside; omega
      simp only [residueTreeRowAt,Bool.false_eq_true,ite_false,ite_eq_right h,dite_eq_left hl]
      apply decodeLeafRow
      have step : j = 13*siteHeight src+(j-13*siteHeight src) := by omega
      simpa only [localTreePass,Bool.false_eq_true,ite_false,leafPass,emittedCountDown_zero,← step] using
        emittedCountDown_leafClock (siteHeight src) (j-13*siteHeight src)

theorem residueTreeCode_decode (src : Source) (up : Bool) :
    (residueTreeCode src up).decode = some (bankTreePass src up) := by
  have len : (bankTreePass src up).length = residueTreeDepth src up := bankTreePass_depth src up
  have one (j : ℕ) (h : j < (bankTreePass src up).length) :
      decodeClock (residueNumberedWidth src) (residueTreeRowAt src up j) = some (bankTreePass src up)[j] := by
    have e := treeRowDecodes src up j (len ▸ h)
    unfold gates at e
    rw [List.getElem?_eq_getElem h,Option.getD_some] at e
    unfold decodeClock
    rw [e]
    change (if h : (bankTreePass src up)[j].gates.Pairwise _ then some (⟨_,h⟩ : Layer _) else none) = _
    rw [dite_eq_left (bankTreePass src up)[j].disjoint]
  change ((List.range (residueTreeDepth src up)).map (residueTreeRowAt src up)).mapM
    (decodeClock (residueNumberedWidth src)) = _
  rw [← len,← List.map_coe_finRange_eq_range,List.map_map,List.mapM_map]
  have result : (List.finRange (bankTreePass src up).length).mapM
      (decodeClock (residueNumberedWidth src) ∘ residueTreeRowAt src up ∘ Fin.val) =
    some ((List.finRange (bankTreePass src up).length).map (fun j => (bankTreePass src up)[j.val])) := by
    generalize List.finRange (bankTreePass src up).length = js
    induction js with
    | nil => rfl
    | cons j js ih => simp [Function.comp_apply,one _ j.isLt,ih]
  rw [result]
  simp [← List.ofFn_eq_map]

theorem emitResidueTree_read (src : Source) (up : Bool) :
    read ((emitResidueTree up).output src.tape).toList = some ⟨residueNumberedWidth src,bankTreePass src up⟩ := by
  rw [emitResidueTree_output,Input.toList_ofList,read_bits]
  have eq := congrArg (Option.map (@Sigma.mk ℕ (fun n => Program (Fin n)) (residueTreeCode src up).width))
    (residueTreeCode_decode src up)
  exact eq

end

end DepthReduction.Uniform.ShorResidueSource

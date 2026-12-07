module

public import DepthReduction.Uniform.ShorResidueBankNumbering
public import DepthReduction.Uniform.ShorResidueGateRow

/-! # The actual placed weighted-copy gate of every CRT site -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open CircuitCode ShorUniform ShorWeightedCopy ShorCountTree ShorProductCandidateTape
open ShorProductCoefficientStream TerminalSeedSerialize TerminalOrigins Exact.ShorModExp
open ShorWideCorrectionTape

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private def k := smallConstant
private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod

/-- Site-major gate count of the simultaneous weighted-scatter clock. -/
@[no_expose] def sourceScatterGateCount : Query := mul sourceBankSites factorCount

theorem sourceScatterGateCount_eval (src : Source) (i : ℕ) :
    sourceScatterGateCount.eval src.tape i = oddBankSize src.crtBound*src.exponentWidth := by
  simp [sourceScatterGateCount,mul,Query.eval,Arith.eval,sourceBankSites_eval,factorCount_eval]

private def site (g : Query) := div g factorCount
private def row (g : Query) := mod g factorCount
private def weight (g : Query) : Query :=
  .reindex packedWeightAt (packAddress 1 (site g) (row g))

private def occurrenceStride : Query :=
  let bound : Query := .reindex sourceCRTBound (k 0)
  add bound (mul sourceRadix bound)

private def occurrenceWire (g f : Query) :=
  add (add factorCount (mul (row g) occurrenceStride)) (sub f (k 3))

private theorem weight_eval (src : Source) (g : Query) (i : ℕ) :
    (weight g).eval src.tape i =
      sourceWeight src (g.eval src.tape i / src.exponentWidth) (g.eval src.tape i % src.exponentWidth) := by
  simp [weight,packAddress_eval,div,mod,site,row,Query.eval,Arith.eval,factorCount_eval,
    sourceWeight,ShorResidueSource.position]

private theorem occurrenceStride_eval (src : Source) (i : ℕ) :
    occurrenceStride.eval src.tape i = occurrenceBlock src := by
  simp [occurrenceStride,add,mul,Query.eval,Arith.eval,k,
    smallConstant_eval _ _ _ (by decide : 0 < 32),sourceCRTBound_eval,sourceRadix_eval,occurrenceBlock]

/-- Every gate uses one exponent copy as its control. Its fanout entries
are precisely the weighted occurrences, relocated to the tree leaves. -/
def scatterGateSpec (src : Source) (g : ℕ) : GateCode :=
  let site := g/src.exponentWidth
  let row := g%src.exponentWidth
  let weight := sourceWeight src site row
  .fanout (siteBankAddress src site row)
    ((List.range weight).map (fun j => siteBankAddress src site
      (src.exponentWidth+lookupColumns src+inputIndex (siteHeight src) (row*occurrenceBlock src+j))))


private theorem scatterGateFields_shape (src : Source) (g : ℕ) :
    nativeGateFields (scatterGateSpec src g) =
      let site := g/src.exponentWidth
      let row := g%src.exponentWidth
      let weight := sourceWeight src site row
      4 :: siteBankAddress src site row :: weight ::
        (List.range weight).map (fun j => siteBankAddress src site
          (src.exponentWidth+lookupColumns src+inputIndex (siteHeight src) (row*occurrenceBlock src+j))) := by
  simp [nativeGateFields,scatterGateSpec,SerializedScan.opcode,SerializedScan.primary,
    SerializedNativeGateRows.extraFields]

@[no_expose] def sourceScatterGateLength (g : Query) : Query := add (k 3) (weight g)

private def br (a b yes no : Query) := chooseQuery (lessQuery a b) yes no

private theorem br_eval (a b yes no : Query) (t : Input) (i : ℕ) :
    (br a b yes no).eval t i =
      if a.eval t i < b.eval t i then yes.eval t i else no.eval t i := by
  have bit : (lessQuery a b).eval t i ≤ 1 := by rw [lessQuery_eval]; exact Bool.toNat_le _
  rw [br,chooseQuery_eval _ _ _ _ _ bit,lessQuery_eval]
  split <;> simp_all

@[no_expose] def sourceScatterGateField (g f : Query) : Query :=
  br f (k 1) (k 4)
    (br f (k 2) (sourceSiteBankAddress (site g) (row g))
      (br f (k 3) (weight g)
        (sourceSiteBankAddress (site g) (sourceScatterPortAt (occurrenceWire g f)))))

theorem sourceScatterGateLength_eval (src : Source) (g : Query) (i : ℕ) :
    (sourceScatterGateLength g).eval src.tape i =
      (nativeGateFields (scatterGateSpec src (g.eval src.tape i))).length := by
  simp [sourceScatterGateLength,add,k,Query.eval,Arith.eval,weight_eval,
    smallConstant_eval _ _ _ (by decide : 3 < 32),nativeGateFields,scatterGateSpec,SerializedScan.opcode,
    SerializedScan.primary,SerializedNativeGateRows.extraFields]
  omega

private theorem scatterPhysicalWire (src : Source) (w : Query) (i : ℕ)
    (lower : src.exponentWidth ≤ w.eval src.tape i) (fit : w.eval src.tape i < copyWidth src) :
    (sourceScatterPortAt w).eval src.tape i = src.exponentWidth+lookupColumns src+
      inputIndex (siteHeight src) (w.eval src.tape i-src.exponentWidth) := by
  let u := w.eval src.tape i-src.exponentWidth
  have room : u < siteOccurrences src := by change w.eval src.tape i < src.exponentWidth+siteOccurrences src at fit; omega
  have h : ((finSumFinEquiv : Fin src.exponentWidth ⊕ Fin (siteOccurrences src) ≃ Fin (copyWidth src)).symm
      ⟨w.eval src.tape i,fit⟩) = .inr ⟨u,room⟩ := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    dsimp [u]
    change w.eval src.tape i = src.exponentWidth+(w.eval src.tape i-src.exponentWidth)
    omega
  rw [sourceScatterPortAt_eval _ _ _ fit,h,siteScatterPorts_numberedLeaf]

theorem sourceScatterGateField_eval (src : Source) (g f : Query) (i : ℕ)
    (gateFit : g.eval src.tape i < oddBankSize src.crtBound*src.exponentWidth)
    (j : Fin (nativeGateFields (scatterGateSpec src (g.eval src.tape i))).length)
    (fieldFit : f.eval src.tape i = j.val) :
    (sourceScatterGateField g f).eval src.tape i =
      (nativeGateFields (scatterGateSpec src (g.eval src.tape i)))[j.val] := by
  let t := src.tape
  let a := g.eval t i/src.exponentWidth
  let r := g.eval t i%src.exponentWidth
  let w := sourceWeight src a r
  have pos : 0 < src.exponentWidth := by by_contra! h; simp [show src.exponentWidth=0 by omega] at gateFit
  have ha : a < oddBankSize src.crtBound := (Nat.div_lt_iff_lt_mul pos).mpr gateFit
  have hr : r < src.exponentWidth := Nat.mod_lt _ pos
  have wl : w ≤ occurrenceBlock src := sourceWeight_le src ⟨a,ha⟩ ⟨r,hr⟩
  have jBound : j.val < 3+w := by
    have bound := j.isLt
    change j.val < (nativeGateFields (scatterGateSpec src (g.eval t i))).length at bound
    simp [nativeGateFields,scatterGateSpec,SerializedNativeGateRows.extraFields,a,r,w] at bound ⊢
    omega
  have aa : (site g).eval t i = a := by
    simp [site,div,Query.eval,Arith.eval,factorCount_eval,a,t]
  have rr : (row g).eval t i = r := by
    simp [row,mod,Query.eval,Arith.eval,factorCount_eval,r,t]
  have ww : (weight g).eval t i = w := weight_eval _ _ _
  have ext : (occurrenceWire g f).eval t i =
      src.exponentWidth+r*occurrenceBlock src+(j.val-3) := by
    simp [occurrenceWire,add,sub,mul,Query.eval,Arith.eval,k,rr,fieldFit,t,
      smallConstant_eval _ _ _ (by decide : 3 < 32),factorCount_eval,occurrenceStride_eval]
  have fieldEq (f' : ℕ) (less : f' < 32) : f.eval t i < (k f').eval t i ↔ j.val < f' := by
    rw [show (k f').eval t i = f' from smallConstant_eval _ _ _ less]
    exact Iff.of_eq (congrArg (· < f') fieldFit)
  rw [sourceScatterGateField,br_eval]
  by_cases z : j.val < 1
  · rw [ite_eq_left ((fieldEq _ (by decide)).mpr z)]
    have q : j.val = 0 := by omega
    simp [q,nativeGateFields,scatterGateSpec,k,smallConstant_eval,SerializedScan.opcode]
  rw [ite_eq_right (fun h => z ((fieldEq _ (by decide)).mp h)),br_eval]
  by_cases o : j.val < 2
  · rw [ite_eq_left ((fieldEq _ (by decide)).mpr o),sourceSiteBankAddress_eval,aa,rr]
    have q : j.val = 1 := by omega
    simp [q,nativeGateFields,scatterGateSpec,a,r,t,SerializedScan.primary]
  rw [ite_eq_right (fun h => o ((fieldEq _ (by decide)).mp h)),br_eval]
  by_cases tw : j.val < 3
  · rw [ite_eq_left ((fieldEq _ (by decide)).mpr tw),ww]
    have q : j.val = 2 := by omega
    simp [q,nativeGateFields,scatterGateSpec,SerializedNativeGateRows.extraFields,a,r,w,t]
  rw [ite_eq_right (fun h => tw ((fieldEq _ (by decide)).mp h)),sourceSiteBankAddress_eval,aa]
  have lower : src.exponentWidth ≤ (occurrenceWire g f).eval t i := by rw [ext]; omega
  have upper : (occurrenceWire g f).eval t i < copyWidth src := by
    rw [ext,copyWidth]
    have q : r*occurrenceBlock src+(j.val-3) < (r+1)*occurrenceBlock src := by
      rw [Nat.succ_mul]
      omega
    simpa only [Nat.add_assoc] using Nat.add_lt_add_left (q.trans_le (Nat.mul_le_mul_right _ hr)) src.exponentWidth
  rw [scatterPhysicalWire _ _ _ lower upper,ext]
  have fieldsShape : nativeGateFields (scatterGateSpec src (g.eval src.tape i)) =
      4 :: siteBankAddress src a r :: w ::
        (List.range w).map (fun p => siteBankAddress src a
          (src.exponentWidth+lookupColumns src+inputIndex (siteHeight src) (r*occurrenceBlock src+p))) :=
    scatterGateFields_shape _ _
  let payload := (List.range w).map (fun p => siteBankAddress src a
    (src.exponentWidth+lookupColumns src+inputIndex (siteHeight src) (r*occurrenceBlock src+p)))
  have width : j.val < (4 :: siteBankAddress src a r :: w :: payload).length :=
    fieldsShape ▸ j.isLt
  trans (4 :: siteBankAddress src a r :: w :: payload)[j.val]'width
  · rw [List.getElem_cons,dite_eq_right (by omega : j.val ≠ 0),
      List.getElem_cons,dite_eq_right (by omega : j.val-1 ≠ 0),
      List.getElem_cons,dite_eq_right (by omega : j.val-1-1 ≠ 0)]
    dsimp only [payload]
    rw [List.getElem_map,List.getElem_range]
    congr 3 <;> omega
  · exact getElem_congr fieldsShape.symm (i := j.val) (j := j.val) rfl width


/-- Lexical site order, then lexical exponent-control order. -/
def scatterRowSpec (src : Source) : List GateCode :=
  (List.range (oddBankSize src.crtBound*src.exponentWidth)).map (scatterGateSpec src)

private def scatterColumns := add (k 3) occurrenceStride
private def scatterStride := add (add sourceResidueBankWidth occurrenceStride) (k 5)

@[no_expose] def emitBankScatter : Transducer :=
  (emitUnary sourceResidueBankWidth).append ((emitUnary (k 1)).append
    (emitGateRow sourceScatterGateCount scatterColumns scatterStride sourceScatterGateLength sourceScatterGateField))

private theorem scatterGateFields_bound (src : Source) (g : ℕ)
    (hg : g < oddBankSize src.crtBound*src.exponentWidth) :
    (nativeGateFields (scatterGateSpec src g)).length ≤ 3+occurrenceBlock src ∧
      ∀ a ∈ nativeGateFields (scatterGateSpec src g), a < residueNumberedWidth src+occurrenceBlock src+5 := by
  let m := src.exponentWidth
  have pos : 0 < m := by by_contra! h; simp [show src.exponentWidth = 0 by simpa [m] using h] at hg
  let site : SiteIndex src := ⟨g/m,(Nat.div_lt_iff_lt_mul pos).mpr hg⟩
  let row : Fin m := ⟨g%m,Nat.mod_lt _ pos⟩
  let weight := sourceWeight src site.val row.val
  have wt : weight ≤ occurrenceBlock src := sourceWeight_le src site row
  have control : siteBankAddress src site.val row.val < residueNumberedWidth src := by
    have e := siteBankAddress_number src site (.inl (.inl row))
    change (residueBankNumbering src (bankPlace src ⟨site,.inl (.inl row)⟩)).val =
      siteBankAddress src site.val row.val at e
    rw [← e]
    exact Fin.isLt _
  have output {j : ℕ} (hj : j < weight) :
      siteBankAddress src site.val (src.exponentWidth+lookupColumns src+
        inputIndex (siteHeight src) (row.val*occurrenceBlock src+j)) < residueNumberedWidth src := by
    have h : row.val*occurrenceBlock src+j < siteOccurrences src := calc
      _ < (row.val+1)*occurrenceBlock src := by rw [Nat.succ_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ row.isLt
    let leaf : Fin (siteOccurrences src) := ⟨row.val*occurrenceBlock src+j,h⟩
    rw [← siteScatterPorts_numberedLeaf src leaf,← siteBankAddress_number]
    exact Fin.isLt _
  rw [scatterGateFields_shape]
  change (4 :: siteBankAddress src site.val row.val :: weight ::
    (List.range weight).map (fun j => siteBankAddress src site.val (src.exponentWidth+lookupColumns src+
      inputIndex (siteHeight src) (row.val*occurrenceBlock src+j)))).length ≤ _ ∧
      ∀ a ∈ (4 :: siteBankAddress src site.val row.val :: weight ::
        (List.range weight).map (fun j => siteBankAddress src site.val (src.exponentWidth+lookupColumns src+
          inputIndex (siteHeight src) (row.val*occurrenceBlock src+j)))), _
  constructor
  · simp only [List.length_cons,List.length_map,List.length_range]
    omega
  · intro a ha
    simp only [List.mem_cons,List.mem_map,List.mem_range] at ha
    rcases ha with rfl|rfl|rfl|⟨j,hj,rfl⟩
    · omega
    · omega
    · omega
    · have h := output hj
      omega

/-- Literal bytes for the common-frame weighted-copy clock, computed
for every CRT residue site from the supplied-square source alone. -/
theorem emitBankScatter_output (src : Source) :
    emitBankScatter.output src.tape =
      Input.ofList (⟨residueNumberedWidth src,[scatterRowSpec src]⟩ : CircuitCode).bits := by
  have cols (i : ℕ) : scatterColumns.eval src.tape i = 3+occurrenceBlock src := by
    simp [scatterColumns,add,k,Query.eval,Arith.eval,occurrenceStride_eval,
      smallConstant_eval _ _ _ (by decide : 3 < 32)]
  have stride : scatterStride.eval src.tape 0 = residueNumberedWidth src+occurrenceBlock src+5 := by
    simp [scatterStride,add,k,Query.eval,Arith.eval,residueNumberedWidth_eval,occurrenceStride_eval,
      smallConstant_eval _ _ _ (by decide : 5 < 32)]
  have count : (scatterRowSpec src).length = oddBankSize src.crtBound*src.exponentWidth := by
    simp [scatterRowSpec]
  have atGate (g : Fin (scatterRowSpec src).length) : (scatterRowSpec src)[g.val] = scatterGateSpec src g.val := by
    simp [scatterRowSpec]
  have row := emitGateRow_output sourceScatterGateCount scatterColumns scatterStride _ _ src.tape
    (scatterRowSpec src) (3+occurrenceBlock src)
    ((sourceScatterGateCount_eval _ _).trans count.symm) cols (by rw [stride]; omega)
    (fun gate mem => by
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
      exact (scatterGateFields_bound src g (List.mem_range.mp hg)).1)
    (fun gate mem p hp => by
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
      rw [stride]
      exact (scatterGateFields_bound src g (List.mem_range.mp hg)).2 p hp)
    (fun g req i eq => by rw [sourceScatterGateLength_eval,eq,atGate])
    (fun g f gate field i eg ef => by
      have fit : gate.eval src.tape i < oddBankSize src.crtBound*src.exponentWidth :=
        eg.symm ▸ count ▸ g.isLt
      let k : Fin (nativeGateFields (scatterGateSpec src (gate.eval src.tape i))).length :=
        ⟨f.val,by rw [eg,← atGate]; exact f.isLt⟩
      have spec := sourceScatterGateField_eval src gate field i fit k ef
      have h : nativeGateFields (scatterGateSpec src (gate.eval src.tape i)) =
          nativeGateFields (scatterRowSpec src)[g.val] := by rw [eg,atGate]
      exact spec.trans (getElem_congr h (i := f.val) (j := f.val) rfl k.isLt))
  rw [emitBankScatter,Transducer.append_output,Transducer.append_output,emitUnary_output,emitUnary_output,
    residueNumberedWidth_eval,show (k 1).eval src.tape 0 = 1 from smallConstant_eval _ _ _ (by decide),
    row,Input.append_ofList,Input.append_ofList]
  simp [CircuitCode.bits,putList]

theorem emitBankScatter_workspace :
    ∃ C, ∀ n, emitBankScatter.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,emitBankScatter.workspaceBits_le⟩

end

end DepthReduction.Uniform.ShorResidueSource

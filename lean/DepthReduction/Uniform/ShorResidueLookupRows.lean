module

public import DepthReduction.Uniform.ShorResidueLookupLayout
public import DepthReduction.Uniform.ShorResidueGateRow

/-! # Emit sorted residue lookup rows on the shared bank chart -/

@[expose] public section

namespace DepthReduction.Uniform.ShorResidueSource

open CircuitCode ShorUniform ShorCountTree TerminalSeedSerialize TerminalOrigins SerializedScan
open ShorProductCoefficientStream ShorProductCandidateTape ShorWideCorrectionTape Exact.ShorModExp

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

noncomputable section

inductive LookupClock where
  | flagCopy | mask | hadamards | gather
  deriving DecidableEq

def siteGateCount (src : Source) : LookupClock → ℕ
  | .flagCopy => lookupRows src
  | .mask => lookupCells src
  | .hadamards => lookupCells src+lookupColumns src
  | .gather => lookupColumns src

def gateControl (src : Source) (kind : LookupClock) (g : ℕ) : ℕ :=
  match kind with
  | .flagCopy | .mask => g
  | .hadamards => lookupCells src+g
  | .gather => lookupCells src+lookupCells src+g

def gateTargetCount (src : Source) (kind : LookupClock) (site g : ℕ) : ℕ :=
  match kind with
  | .flagCopy => lookupColumns src
  | .mask => ((sourceTruthBit.eval src.tape
      (truthPosition src.tape site (g/lookupColumns src) (g%lookupColumns src))).testBit 0).toNat
  | .hadamards => 0
  | .gather => lookupRows src

def gateTarget (src : Source) (kind : LookupClock) (g u : ℕ) : ℕ :=
  match kind with
  | .flagCopy => lookupRows src+g*lookupColumns src+u
  | .mask => lookupCells src+g+u
  | .hadamards => 0
  | .gather => lookupCells src+lookupColumns src*u+g

def rowPort (src : Source) (kind : LookupClock) (w : ℕ) : ℕ :=
  if kind = .flagCopy then flagCopyPort src w else lookupPort src w

def lookupGateSpec (src : Source) (kind : LookupClock) (site g : ℕ) : GateCode :=
  if kind = .hadamards then .H (gateControl src kind g) else
    .fanout (gateControl src kind g) ((List.range (gateTargetCount src kind site g)).map (gateTarget src kind g))

def placedLookupRows (src : Source) (kind : LookupClock) : List GateCode :=
  (List.range (oddBankSize src.crtBound*siteGateCount src kind)).map fun j =>
    let i := j/siteGateCount src kind
    (lookupGateSpec src kind i (j%siteGateCount src kind)).mapWires (siteBankAddress src i ∘ rowPort src kind)

private def k := smallQuery
private def add := Query.arithAt .add
private def sub := Query.arithAt .sub
private def mul := Query.arithAt .mul
private def div := Query.arithAt .div
private def mod := Query.arithAt .mod

private def rowsAt := add sourceOccurrenceCount (k 1)
private def cellsAt := mul rowsAt sourceBankColumns
private def treeBase := add factorCount sourceBankColumns
private def flagsBase := add treeBase sourceSiteTreeWidth

private theorem rowsAt_eval (src : Source) (i : ℕ) : rowsAt.eval src.tape i = lookupRows src := by
  simp [rowsAt,add,k,Query.eval,Arith.eval,smallQuery_eval,sourceOccurrenceCount_eval,lookupRows,siteOccurrences]

private theorem cellsAt_eval (src : Source) (i : ℕ) : cellsAt.eval src.tape i = lookupCells src := by
  change rowsAt.eval src.tape i*sourceBankColumns.eval src.tape i = _
  rw [rowsAt_eval,sourceBankColumns_eval]

private def branch (a b yes no : Query) : Query := chooseQuery (lessQuery a b) yes no

private theorem branch_eval (a b yes no : Query) (t : Input) (i : ℕ) :
    (branch a b yes no).eval t i = if a.eval t i < b.eval t i then yes.eval t i else no.eval t i := by
  rw [branch,chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),lessQuery_eval]
  split <;> simp_all

private def portAt (kind : LookupClock) (wire : Query) : Query :=
  match kind with
  | .flagCopy => branch wire rowsAt (add treeBase wire) (add flagsBase (sub wire rowsAt))
  | _ =>
    let limit := add cellsAt cellsAt
    branch wire limit (add flagsBase wire) (add factorCount (sub wire limit))

private theorem portAt_eval (src : Source) (kind : LookupClock) (wire : Query) (i : ℕ) :
    (portAt kind wire).eval src.tape i = rowPort src kind (wire.eval src.tape i) := by
  cases kind <;> simp [portAt,rowPort,branch_eval,flagCopyPort,lookupPort,treeBase,flagsBase,
    add,sub,Query.eval,Arith.eval,rowsAt_eval,cellsAt_eval,sourceBankColumns_eval,
    factorCount_eval,sourceSiteTreeWidth_eval,Nat.add_assoc]

private def perSite (kind : LookupClock) : Query :=
  match kind with
  | .flagCopy => rowsAt
  | .mask => cellsAt
  | .hadamards => add cellsAt sourceBankColumns
  | .gather => sourceBankColumns

private theorem perSite_eval (src : Source) (kind : LookupClock) (i : ℕ) :
    (perSite kind).eval src.tape i = siteGateCount src kind := by
  cases kind <;> simp [perSite,siteGateCount,sourceBankColumns_eval,rowsAt_eval,cellsAt_eval,add,Query.eval,Arith.eval]

private def controlAt (kind : LookupClock) (g : Query) : Query :=
  match kind with
  | .flagCopy | .mask => g
  | .hadamards => add cellsAt g
  | .gather => add (add cellsAt cellsAt) g

private theorem controlAt_eval (src : Source) (kind : LookupClock) (g : Query) (i : ℕ) :
    (controlAt kind g).eval src.tape i = gateControl src kind (g.eval src.tape i) := by
  cases kind <;> simp [controlAt,gateControl,add,Query.eval,Arith.eval,cellsAt_eval]

private def targetCountAt (kind : LookupClock) (site g : Query) : Query :=
  match kind with
  | .flagCopy => sourceBankColumns
  | .mask => mod (.reindex sourceTruthBit (packAddress 8 site
      (packAddress 2 (div g sourceBankColumns) (mod g sourceBankColumns)))) (k 2)
  | .hadamards => k 0
  | .gather => rowsAt

private theorem residueModTwo (n : ℕ) : n%2 = (n.testBit 0).toNat := by
  rw [Nat.testBit_zero]
  have h := Nat.mod_lt n (by decide : 0 < 2)
  by_cases one : n%2 = 1
  · simp [one]
  · simp [show n%2 = 0 by omega]

private theorem targetCountAt_eval (src : Source) (kind : LookupClock) (site g : Query) (i : ℕ) :
    (targetCountAt kind site g).eval src.tape i = gateTargetCount src kind (site.eval src.tape i) (g.eval src.tape i) := by
  cases kind with
  | mask =>
    change (sourceTruthBit.eval src.tape ((packAddress 8 site
      (packAddress 2 (div g sourceBankColumns) (mod g sourceBankColumns))).eval src.tape i))%
        (k 2).eval src.tape i = _
    rw [packAddress_eval,packAddress_eval,show (k 2).eval src.tape i = 2 from smallQuery_eval ..]
    simp only [gateTargetCount,truthPosition,div,mod,Query.eval,Arith.eval,sourceBankColumns_eval]
    exact residueModTwo _
  | flagCopy | hadamards | gather => simp [targetCountAt,gateTargetCount,rowsAt_eval,sourceBankColumns_eval,k,smallQuery_eval]

private def targetAt (kind : LookupClock) (g u : Query) : Query :=
  match kind with
  | .flagCopy => add (add rowsAt (mul g sourceBankColumns)) u
  | .mask => add (add cellsAt g) u
  | .hadamards => k 0
  | .gather => add (add cellsAt (mul sourceBankColumns u)) g

private theorem targetAt_eval (src : Source) (kind : LookupClock) (g u : Query) (i : ℕ) :
    (targetAt kind g u).eval src.tape i = gateTarget src kind (g.eval src.tape i) (u.eval src.tape i) := by
  cases kind <;> simp [targetAt,gateTarget,add,mul,k,Query.eval,Arith.eval,rowsAt_eval,cellsAt_eval,
    sourceBankColumns_eval,smallQuery_eval]

private def siteFor (kind : LookupClock) (g : Query) := div g (perSite kind)
private def gateFor (kind : LookupClock) (g : Query) := mod g (perSite kind)

private def fieldsAt (kind : LookupClock) (g : Query) : Query :=
  if kind = .hadamards then k 2 else add (k 3) (targetCountAt kind (siteFor kind g) (gateFor kind g))

private def fieldAt (kind : LookupClock) (g f : Query) : Query :=
  let site := siteFor kind g
  let gate := gateFor kind g
  let pos := fun w => sourceSiteBankAddress site (portAt kind w)
  branch f (k 1) (k (if kind = .hadamards then 0 else 4))
    (branch f (k 2) (pos (controlAt kind gate))
      (branch f (k 3) (targetCountAt kind site gate) (pos (targetAt kind gate (sub f (k 3))))))

private theorem fieldsAt_eval (src : Source) (kind : LookupClock) (g : Query) (i : ℕ) :
    (fieldsAt kind g).eval src.tape i =
      (nativeGateFields (lookupGateSpec src kind (g.eval src.tape i/siteGateCount src kind)
        (g.eval src.tape i%siteGateCount src kind))).length := by
  by_cases h : kind = .hadamards <;> simp [fieldsAt,h,k,smallQuery_eval,lookupGateSpec,nativeGateFields,
    opcode,primary,SerializedNativeGateRows.extraFields,add,Query.eval,Arith.eval,targetCountAt_eval,
    siteFor,gateFor,div,mod,perSite_eval,Nat.add_comm] <;> omega

private theorem fieldAt_eval (src : Source) (kind : LookupClock) (g f : Query) (i : ℕ)
    (fit : f.eval src.tape i < (nativeGateFields (lookupGateSpec src kind
      (g.eval src.tape i/siteGateCount src kind) (g.eval src.tape i%siteGateCount src kind))).length) :
    let site := g.eval src.tape i/siteGateCount src kind
    let j := g.eval src.tape i%siteGateCount src kind
    let addr := siteBankAddress src site ∘ rowPort src kind
    (fieldAt kind g f).eval src.tape i =
      (nativeGateFields ((lookupGateSpec src kind site j).mapWires addr))[f.eval src.tape i]'(by
        cases kind <;> simpa [lookupGateSpec,nativeGateFields,GateCode.mapWires,SerializedNativeGateRows.extraFields] using fit) := by
  let site := g.eval src.tape i/siteGateCount src kind
  let j := g.eval src.tape i%siteGateCount src kind
  let u := f.eval src.tape i
  let addr := siteBankAddress src site ∘ rowPort src kind
  have si : (siteFor kind g).eval src.tape i = site := by simp [siteFor,div,Query.eval,Arith.eval,perSite_eval,site]
  have ji : (gateFor kind g).eval src.tape i = j := by simp [gateFor,mod,Query.eval,Arith.eval,perSite_eval,j]
  have p (w : Query) :
      (sourceSiteBankAddress (siteFor kind g) (portAt kind w)).eval src.tape i = addr (w.eval src.tape i) := by
    rw [sourceSiteBankAddress_eval,si,portAt_eval]
    rfl
  have ctl : (controlAt kind (gateFor kind g)).eval src.tape i = gateControl src kind j := by rw [controlAt_eval,ji]
  have amt : (targetCountAt kind (siteFor kind g) (gateFor kind g)).eval src.tape i =
      gateTargetCount src kind site j := by rw [targetCountAt_eval,si,ji]
  have out : (targetAt kind (gateFor kind g) (sub f (k 3))).eval src.tape i = gateTarget src kind j (u-3) := by
    rw [targetAt_eval,ji]
    simp [sub,k,Query.eval,Arith.eval,smallQuery_eval,u]
  have mappedFit : u < (nativeGateFields ((lookupGateSpec src kind site j).mapWires addr)).length := by
    cases kind <;> simpa [lookupGateSpec,nativeGateFields,GateCode.mapWires,SerializedNativeGateRows.extraFields,u,site,j] using fit
  change _ = (nativeGateFields ((lookupGateSpec src kind site j).mapWires addr))[u]'mappedFit
  have out' : (targetAt kind (gateFor kind g) (sub f (smallQuery 3))).eval src.tape i = gateTarget src kind j (u-3) := out
  simp only [fieldAt,branch_eval,k,smallQuery_eval,p,ctl,amt,out']
  change (if u < 1 then _ else if u < 2 then _ else if u < 3 then _ else _) = _
  change u < (nativeGateFields (lookupGateSpec src kind site j)).length at fit
  by_cases h : kind = .hadamards
  · have small : u < 2 := by simpa [lookupGateSpec,h,nativeGateFields,SerializedNativeGateRows.extraFields] using fit
    interval_cases u <;> simp [lookupGateSpec,h,nativeGateFields,GateCode.mapWires,opcode,primary,
      SerializedNativeGateRows.extraFields]
  · by_cases small : u < 3
    · interval_cases u <;> simp [lookupGateSpec,h,nativeGateFields,GateCode.mapWires,opcode,primary,
        SerializedNativeGateRows.extraFields]
    · have range : u-3 < gateTargetCount src kind site j := by
        simp [lookupGateSpec,h,nativeGateFields,SerializedNativeGateRows.extraFields] at fit
        omega
      simp only [show ¬ u < 1 by omega,show ¬ u < 2 by omega,small,ite_false,
        lookupGateSpec,h,GateCode.mapWires,nativeGateFields,opcode,primary,SerializedNativeGateRows.extraFields]
      simp only [List.getElem_cons,dite_eq_right (by omega : u ≠ 0),
        dite_eq_right (by omega : u-1 ≠ 0),dite_eq_right (by omega : u-1-1 ≠ 0),
        List.getElem_map,List.getElem_range,Nat.sub_sub,show u-(1+1) ≠ 0 by omega,
        dite_false,Nat.reduceAdd]


private def gateCountAt (kind : LookupClock) : Query := mul sourceBankSites (perSite kind)
private def fieldBound : Query := add (add rowsAt sourceBankColumns) (k 3)
private def fieldStride : Query := add (add (add sourceResidueBankWidth rowsAt) sourceBankColumns) (k 5)

/-- The selected parallel clock is generated by scanning only the source
and computing its outgoing gate fields. -/
@[no_expose] def emitLookupRow (kind : LookupClock) : Transducer :=
  emitGateRow (gateCountAt kind) fieldBound fieldStride (fieldsAt kind) (fieldAt kind)

def lookupLocalWidth (src : Source) (kind : LookupClock) : ℕ :=
  if kind = .flagCopy then flagCopyWidth src else lookupWidth src

private theorem targetCount_bound (src : Source) (kind : LookupClock) (site g : ℕ) :
    gateTargetCount src kind site g ≤ lookupRows src+lookupColumns src := by
  cases kind with
  | mask =>
    have rows : 1 ≤ lookupRows src := by simp [lookupRows]
    exact (Bool.toNat_le _).trans (by omega)
  | flagCopy | hadamards | gather => simp [gateTargetCount]

private theorem ctl_fit (src : Source) (kind : LookupClock) (g : ℕ) (hg : g < siteGateCount src kind) :
    gateControl src kind g < lookupLocalWidth src kind := by
  cases kind <;> simp [gateControl,lookupLocalWidth,lookupWidth,flagCopyWidth,siteGateCount] at hg ⊢ <;> omega

private theorem target_fit (src : Source) (kind : LookupClock) (site g u : ℕ)
    (hg : g < siteGateCount src kind) (hu : u < gateTargetCount src kind site g) :
    gateTarget src kind g u < lookupLocalWidth src kind := by
  cases kind with
  | flagCopy =>
    change g < lookupRows src at hg
    change u < lookupColumns src at hu
    have bound := Nat.mul_le_mul_right (lookupColumns src) (Nat.succ_le_of_lt hg)
    rw [Nat.succ_mul] at bound
    change lookupRows src+g*lookupColumns src+u < lookupRows src+lookupRows src*lookupColumns src
    omega
  | mask =>
    change g < lookupCells src at hg
    have small : u < 1 := hu.trans_le (Bool.toNat_le _)
    change lookupCells src+g+u < lookupCells src+lookupCells src+lookupColumns src
    omega
  | hadamards => simp [gateTargetCount] at hu
  | gather =>
    change g < lookupColumns src at hg
    change u < lookupRows src at hu
    have bound := Nat.mul_le_mul_left (lookupColumns src) (Nat.succ_le_of_lt hu)
    rw [Nat.mul_succ,Nat.mul_comm (lookupColumns src) (lookupRows src)] at bound
    change lookupCells src+lookupColumns src*u+g < lookupCells src+lookupCells src+lookupColumns src
    have e : lookupCells src = lookupRows src*lookupColumns src := rfl
    omega

private theorem addr_fit (src : Source) (kind : LookupClock) (site : SiteIndex src) (wire : ℕ)
    (fits : wire < lookupLocalWidth src kind) :
    siteBankAddress src site.val (rowPort src kind wire) < residueNumberedWidth src := by
  cases kind with
  | flagCopy =>
    have w : wire < flagCopyWidth src := fits
    rw [show rowPort src .flagCopy wire = flagCopyPort src wire from rfl,← bankFlagCopyPlace_number src site ⟨wire,w⟩]
    exact (bankFlagCopyPlace src site ⟨wire,w⟩).isLt
  | mask | hadamards | gather =>
    have w : wire < lookupWidth src := fits
    change siteBankAddress src site.val (lookupPort src wire) < _
    rw [← bankLookupPlace_number src site ⟨wire,w⟩]
    exact (bankLookupPlace src site ⟨wire,w⟩).isLt

private theorem rowBounds (src : Source) (kind : LookupClock) :
    ∀ gate ∈ placedLookupRows src kind, (nativeGateFields gate).length ≤ lookupRows src+lookupColumns src+3 ∧
      ∀ a ∈ nativeGateFields gate, a < residueNumberedWidth src+lookupRows src+lookupColumns src+5 := by
  intro gate h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  have inside := List.mem_range.mp hp
  let n := siteGateCount src kind
  change p < oddBankSize src.crtBound*n at inside
  have nz : 0 < n := by by_contra! h; rw [show n=0 by omega,Nat.mul_zero] at inside; omega
  let site : SiteIndex src := ⟨p/n,(Nat.div_lt_iff_lt_mul nz).mpr inside⟩
  let ctl := p%n
  let addr := siteBankAddress src site.val ∘ rowPort src kind
  have hg : ctl < siteGateCount src kind := Nat.mod_lt _ nz
  have fit (w : ℕ) (localFit : w < lookupLocalWidth src kind) : addr w < residueNumberedWidth src :=
    addr_fit src kind site w localFit
  have small := targetCount_bound src kind site.val ctl
  have root := fit _ (ctl_fit src kind ctl hg)
  change (nativeGateFields ((lookupGateSpec src kind site.val ctl).mapWires addr)).length ≤ _ ∧
    ∀ a ∈ nativeGateFields ((lookupGateSpec src kind site.val ctl).mapWires addr),
      a < residueNumberedWidth src+lookupRows src+lookupColumns src+5
  by_cases had : kind = .hadamards
  · simp [had] at root
    simp [lookupGateSpec,had,nativeGateFields,GateCode.mapWires,opcode,primary,SerializedNativeGateRows.extraFields]
    omega
  · simp only [lookupGateSpec,had,ite_false,GateCode.mapWires,nativeGateFields,opcode,primary,
      SerializedNativeGateRows.extraFields,List.length_cons,List.length_map,List.length_range,List.mem_cons]
    refine ⟨by omega,?_⟩
    intro b hb
    rcases hb with rfl | rfl | rfl | tail
    · omega
    · omega
    · omega
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp tail
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      have bounded := fit _ (target_fit src kind site.val ctl u hg (List.mem_range.mp hu))
      omega

/-- Exact bytes for one sorted-site row on the global residue layout. -/
theorem emitLookupRow_output (src : Source) (kind : LookupClock) :
    (emitLookupRow kind).output src.tape = Input.ofList (putList putGate (placedLookupRows src kind)) := by
  let row := placedLookupRows src kind
  have n (i : ℕ) : fieldBound.eval src.tape i = lookupRows src+lookupColumns src+3 := by
    simp [fieldBound,add,k,Query.eval,Arith.eval,rowsAt_eval,sourceBankColumns_eval,smallQuery_eval]
  have stride : fieldStride.eval src.tape 0 = residueNumberedWidth src+lookupRows src+lookupColumns src+5 := by
    simp [fieldStride,add,k,Query.eval,Arith.eval,rowsAt_eval,sourceBankColumns_eval,smallQuery_eval,residueNumberedWidth_eval]
  have count : (gateCountAt kind).eval src.tape 0 = row.length := by
    simp [gateCountAt,mul,Query.eval,Arith.eval,sourceBankSites_eval,perSite_eval,row,placedLookupRows]
  refine emitGateRow_output _ _ _ _ _ _ _ _ count n (by rw [stride]; omega)
    (fun g hg => (rowBounds src kind g hg).1)
    (fun g hg a ha => by rw [stride]; exact (rowBounds src kind g hg).2 a ha) ?_ ?_
  · intro j g i gj
    rw [fieldsAt_eval,gj]
    by_cases h : kind = .hadamards <;> simp [row,placedLookupRows,lookupGateSpec,h,nativeGateFields,GateCode.mapWires,SerializedNativeGateRows.extraFields]
  · intro j f g field i gj fj
    have equal : row[j.val] = ((lookupGateSpec src kind (j.val/siteGateCount src kind)
        (j.val%siteGateCount src kind)).mapWires (siteBankAddress src (j.val/siteGateCount src kind) ∘ rowPort src kind)) := by
      simp [row,placedLookupRows]
    have fit : field.eval src.tape i < (nativeGateFields (lookupGateSpec src kind
        (g.eval src.tape i/siteGateCount src kind) (g.eval src.tape i%siteGateCount src kind))).length := by
      have bound := calc
        f.val < (nativeGateFields row[j.val]).length := f.isLt
        _ = _ := congrArg (fun raw => (nativeGateFields raw).length) equal
      rw [gj,fj]
      by_cases h : kind = .hadamards <;> simpa [lookupGateSpec,h,nativeGateFields,GateCode.mapWires,
        SerializedNativeGateRows.extraFields] using bound
    have value := fieldAt_eval src kind g field i fit
    simp only [gj,fj,← equal] at value
    exact value

theorem emitLookupRow_workspace (kind : LookupClock) :
    ∃ C, ∀ n, (emitLookupRow kind).workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_,(emitLookupRow kind).workspaceBits_le⟩

end
end DepthReduction.Uniform.ShorResidueSource

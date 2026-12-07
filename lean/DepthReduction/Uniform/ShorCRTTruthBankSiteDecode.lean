module

public import DepthReduction.Uniform.ShorCRTTruthBankSiteSchedule

/-! # Exact raw-clock decoding for the emitted CRT site bank -/

@[expose] public section

namespace DepthReduction.Uniform.ShorCRTTruthBankSiteDecode

open Circuit CircuitCode ShorUniform
open ShorManySum (sourceArms)
open ShorCRTNativePipeline (numberedWidth)
open ShorCRTTruthBankSiteAction (clockCount Site Local numberedProgram numberedProgram_depth numberedProgram_gates)
open ShorIntervalSource (clocks_decode_rename)
open ShorIntervalTreeClock (gates)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

noncomputable section

/-- The gate records in one bank clock, ordered by site rank and the
original clock order within each site. -/
def row (wide : Bool) (src : Source) (i : ℕ) : List GateCode :=
  (List.finRange (sourceArms src)).flatMap fun s =>
    (((ShorCRTTruthSiteEmit.code wide src s).clocks[i]?).getD []).map
      (GateCode.mapWires (ShorCRTTruthSitePorts.numberedAddress wide src s.val))

/-- The circuit description on the full numbered Shor layout. -/
def code (wide : Bool) (src : Source) : CircuitCode :=
  ⟨numberedWidth src,(List.range (clockCount src)).map (row wide src)⟩

private theorem mapM_default {A B : Type} (f : A → Option B) (a : A) (b : B) (idle : f a = some b)
    (raw : List A) (p : List B) (ok : raw.mapM f = some p) (i : ℕ) :
    f (raw[i]?.getD a) = some (p[i]?.getD b) := by
  induction raw generalizing p i with
  | nil =>
    simp at ok
    subst p
    simpa using idle
  | cons g raw ih =>
    cases one : f g with
    | none => simp [List.mapM_cons,one] at ok
    | some l =>
      cases rest : raw.mapM f with
      | none => simp [List.mapM_cons,one,rest] at ok
      | some q =>
        simp [List.mapM_cons,one,rest] at ok
        subst p
        cases i with
        | zero => exact one
        | succ i => exact ih q rest i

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

private theorem decodeClock_placed {w W : ℕ} (e : Fin w ↪ Fin W) (f : ℕ → ℕ)
    (chart : ∀ i : Fin w, f i.val = (e i).val) (raw : List GateCode) (l : Layer (Fin w))
    (decoded : decodeClock w raw = some l) :
    decodeClock W (raw.map (GateCode.mapWires f)) = some (l.rename e) := by
  have one : [raw].mapM (decodeClock w) = some [l] := by simp [List.mapM_cons,decoded]
  have placed := clocks_decode_rename e f chart [raw] [l] one
  change (decodeClock W (raw.map (GateCode.mapWires f))).bind (fun a => some [a]) = some [l.rename e] at placed
  cases h : decodeClock W (raw.map (GateCode.mapWires f)) with
  | none => rw [h] at placed; contradiction
  | some a =>
    rw [h] at placed
    exact congrArg some (List.cons.inj (Option.some.inj placed)).1

private theorem siteGates_decode (wide : Bool) (src : Source) (i : ℕ) (s : Site src) :
    ((((ShorCRTTruthSiteEmit.code wide src s).clocks[i]?).getD []).map
      (GateCode.mapWires (ShorCRTTruthSitePorts.numberedAddress wide src s.val))).mapM
        (GateCode.decode (numberedWidth src)) =
      some ((gates (ShorCRTTruthSiteEmit.program wide src s) i).map
        (Gate.rename (ShorCRTTruthSitePorts.siteEmbedding wide src s))) := by
  let raw := (ShorCRTTruthSiteEmit.code wide src s).clocks
  let p := ShorCRTTruthSiteEmit.program wide src s
  let e := ShorCRTTruthSitePorts.siteEmbedding wide src s
  let addr := ShorCRTTruthSitePorts.numberedAddress wide src s.val
  have pcode : raw.mapM (decodeClock (ShorCRTTruthSiteEmit.width (ShorRawCRTArm.addressWidth src)
      (ShorRawCRTArm.digits wide src))) = some p := ShorCRTTruthSiteEmit.code_decode wide src s
  have idle : decodeClock (ShorCRTTruthSiteEmit.width (ShorRawCRTArm.addressWidth src)
      (ShorRawCRTArm.digits wide src)) [] = some Circuit.idle := by simp [decodeClock,Circuit.idle]
  have here := mapM_default _ [] Circuit.idle idle raw p pcode i
  have relocated := decodeClock_placed e addr
    (fun q => (ShorCRTTruthSitePorts.siteEmbedding_numbered wide src s q).symm) _ _ here
  exact decodeClock_gates _ _ relocated

private theorem rowGates_decode (wide : Bool) (src : Source) (i : ℕ) :
    (row wide src i).mapM (GateCode.decode (numberedWidth src)) = some (gates (numberedProgram wide src) i) := by
  rw [row,numberedProgram_gates]
  let raw := fun s : Site src => (((ShorCRTTruthSiteEmit.code wide src s).clocks[i]?).getD []).map
    (GateCode.mapWires (ShorCRTTruthSitePorts.numberedAddress wide src s.val))
  let typed := fun s : Site src => (gates (ShorCRTTruthSiteEmit.program wide src s) i).map
    (Gate.rename (ShorCRTTruthSitePorts.siteEmbedding wide src s))
  change ((List.finRange _).flatMap raw).mapM (GateCode.decode (numberedWidth src)) =
    some ((List.finRange _).flatMap typed)
  generalize List.finRange (sourceArms src) = sites
  induction sites with
  | nil => rfl
  | cons s sites ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.mapM_append,show (raw s).mapM _ = some (typed s) from
      siteGates_decode wide src i s,ih]
    rfl

theorem row_decode (wide : Bool) (src : Source) (i : ℕ) (fit : i < (numberedProgram wide src).length) :
    decodeClock (numberedWidth src) (row wide src i) = some (numberedProgram wide src)[i] := by
  have dec := rowGates_decode wide src i
  unfold gates at dec
  rw [List.getElem?_eq_getElem fit,Option.getD_some] at dec
  unfold decodeClock
  rw [dec]
  change (if h : (numberedProgram wide src)[i].gates.Pairwise (fun g z => Disjoint g.support z.support)
      then some (⟨_,h⟩ : Layer (Fin (numberedWidth src))) else none) = _
  rw [dite_eq_left (numberedProgram wide src)[i].disjoint]

/-- Raw serialization decodes to the exact clock list on the global
numbered chart, with no choice of site permutation or gate ordering. -/
theorem code_decode (wide : Bool) (src : Source) : (code wide src).decode = some (numberedProgram wide src) := by
  let p := numberedProgram wide src
  have len : p.length = clockCount src := numberedProgram_depth wide src
  change ((List.range _).map _).mapM _ = _
  rw [← len,← List.map_coe_finRange_eq_range,List.map_map,List.mapM_map]
  have all : (List.finRange p.length).mapM (fun j => decodeClock (numberedWidth src) (row wide src j.val)) =
      some ((List.finRange p.length).map (fun j => p[j.val])) := by
    generalize List.finRange p.length = js
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [List.mapM_cons,List.map_cons,row_decode wide src _ j.isLt,ih]
      rfl
  change (List.finRange p.length).mapM (fun j => decodeClock (numberedWidth src) (row wide src j.val)) = some p
  rw [all,← List.ofFn_eq_map]
  simp

end
end DepthReduction.Uniform.ShorCRTTruthBankSiteDecode

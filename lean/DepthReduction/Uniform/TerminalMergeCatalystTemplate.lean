module

public import DepthReduction.Uniform.TerminalMergeCatalystPlacement

/-! # Emit and decode a routed native clock of the explicit catalyst template -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit Manuscript Merge Manuscript.Pair PairData Paper.Composition CircuitCode TerminalInput
  CatalystSplitting TerminalMergeRecords TerminalNameFlatten TerminalSeedSerialize TerminalMergeSchedule TerminalNamedCut
  TerminalSerializedChain TerminalMergeBanks ShorProductCoefficientStream ShorProductExtensionPacking
  PairingQueries ShorWideStream

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

abbrev CatalystTemplateWires (m : ℕ) := Reg (m+1) ⊕ CanonicalKappaAnc m
abbrev CatalystTemplateWidth (m : ℕ) := Fintype.card (CatalystTemplateWires m)

/-- The selected clock of the explicit template, padded by idle. The
preparation's first three clocks are the seed prefix. Later clocks
are the actual truth-table load and erase implementation. -/
def canonicalTemplateLayer (m clock : ℕ) : Layer (Fin (CatalystTemplateWidth m)) :=
  ((canonicalKappaProgram m)[clock]?.getD idle).rename (Fintype.equivFin _).toEmbedding

def canonicalTemplateCodes (m clock : ℕ) : List GateCode := (canonicalTemplateLayer m clock).gates.map GateCode.encode

private def canonicalTemplateWireAt (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth ambient site : Query) {m : ℕ} : CatalystTemplateWires m → Query
  | .inl (S,u) => rawCanonicalDataAddress k bound banks oldWidth retiredWidth site (smallQuery (subsetName S)) (smallQuery u.val)
  | .inr (.inl q) => rawCanonicalSeedAddress k bound ambient site (smallQuery (Fintype.equivFin _ q).val)
  | .inr (.inr q) => rawCanonicalWorkAddress k bound ambient site (smallQuery (Fintype.equivFin _ q).val)

/-- Precompute each local endpoint's coordinate in the fixed template.
Only the catalyst site is addressed at runtime. -/
@[no_expose] def rawCanonicalTemplateWire (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth ambient site : Query) (m wire : ℕ) : Query :=
  if hit : wire < CatalystTemplateWidth m then
    canonicalTemplateWireAt k bound banks oldWidth retiredWidth ambient site
      ((Fintype.equivFin (CatalystTemplateWires m)).symm ⟨wire,hit⟩)
  else smallQuery 0

theorem rawCanonicalTemplateWire_outside (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth ambient site : Query) (m wire : ℕ) (t : Input) (i : ℕ)
    (outside : ¬ wire < CatalystTemplateWidth m) :
    (rawCanonicalTemplateWire k bound banks oldWidth retiredWidth ambient site m wire).eval t i = 0 := by
  rw [rawCanonicalTemplateWire,dite_eq_right outside,smallQuery_eval]

private theorem catalystCoordinateCast {m n : ℕ} (agree : m = n) (q : Reg m) :
    let x := (Equiv.cast (congrArg Reg agree)) q
    subsetName x.1 = subsetName q.1 ∧ x.2.val = q.2.val := by
  cases agree
  exact ⟨rfl,rfl⟩

/-- Compose the finite template numbering with the actual placed site. -/
def canonicalNumberedSitePlace (s : RoundState) {bs : List (Poly (Merge.Sym s.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks s.chain)) (rows : List (Poly (Pos s.chain)))
    (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (old : s.chain.Register → ℕ) (inj : Function.Injective old) (a : CatalystSite s.chain) :
    Fin (CatalystTemplateWidth (catalystSiteArity a-1)) ↪ Fin (CanonicalMergeWidth s) :=
  (Fintype.equivFin (CatalystTemplateWires (catalystSiteArity a-1))).symm.toEmbedding.trans (canonicalSitePlace s h rows order old inj a)

theorem rawCanonicalTemplateWire_eval (k bound : ℕ) (banks : Transducer) (oldWidth retiredWidth ambient site : Query)
    (s : RoundState) (name : s.chain.Name → ℕ) (inj : Function.Injective name)
    (cuts : List (List ℕ)) (table : CutTable s.chain name cuts) (hd : IsHD s.chain) (hro : NoReadOnly s.chain)
    (bounded : DegreeLE s.chain bound)
    {bs : List (Poly (Merge.Sym s.chain))} (h : List.Forall₂ List.Perm bs (symBanks s.chain))
    (rows : List (Poly (Pos s.chain))) (order : List.Forall₂ List.Perm rows (transportedBanks bs h))
    (bankExact : banks.output (mergeTape cuts (encodedBanks s.chain name)) =
      nestedNameTape (encodedBanks (factorChildChain rows) (factorPositionCode (fun x : s.chain.Register => name x.val))))
    (oldExact : oldWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 =
      (activeNames s.chain).length + Fintype.card s.spectators.Wire)
    (retExact : retiredWidth.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = Fintype.card (RetT s.chain))
    (base : ambient.eval (mergeTape cuts (encodedBanks s.chain name)) 0 = CanonicalMergeOldWidth s)
    (i : ℕ) (room : i < ((mergeTape cuts (encodedBanks s.chain name)).length+2)^k)
    (a : CatalystSite s.chain) (siteCode : site.eval (mergeTape cuts (encodedBanks s.chain name)) i =
      catalystSiteKey (fun w : s.chain.Register => name w.val) a)
    (q : Fin (CatalystTemplateWidth (catalystSiteArity a-1))) :
    let t := mergeTape cuts (encodedBanks s.chain name)
    let old := fun w : s.chain.Register => name w.val
    (rawCanonicalTemplateWire k bound banks oldWidth retiredWidth ambient site (catalystSiteArity a-1) q.val).eval t i =
      (canonicalNumberedSitePlace s h rows order old (inj.comp Subtype.val_injective) a q).val := by
  let t := mergeTape cuts (encodedBanks s.chain name)
  let old := fun w : s.chain.Register => name w.val
  have oldInj : Function.Injective old := inj.comp Subtype.val_injective
  let u := (Fintype.equivFin (CatalystTemplateWires (catalystSiteArity a-1))).symm q
  change (rawCanonicalTemplateWire k bound banks oldWidth retiredWidth ambient site (catalystSiteArity a-1) q.val).eval t i =
    (canonicalSitePlace s h rows order old oldInj a u).val
  rw [rawCanonicalTemplateWire,dite_eq_left q.isLt]
  change (canonicalTemplateWireAt k bound banks oldWidth retiredWidth ambient site u).eval t i = _
  cases u with
  | inl v =>
    have vals := catalystCoordinateCast (Nat.sub_add_cancel (catalystSiteArity_pos a)) v
    rw [canonicalTemplateWireAt,canonicalSitePlace_data]
    exact rawCanonicalDataAddress_eval k bound banks oldWidth retiredWidth site _ _ s name inj cuts table hd hro bounded
      h rows order bankExact oldExact retExact i room a (canonicalSiteReg a v).1 (canonicalSiteReg a v).2
      siteCode ((smallQuery_eval _ _ _).trans vals.1.symm) ((smallQuery_eval _ _ _).trans vals.2.symm)
  | inr v =>
    cases v with
    | inl b =>
      rw [canonicalTemplateWireAt,canonicalSitePlace_seed]
      exact rawCanonicalSeedAddress_eval k bound ambient site _ s.chain name inj cuts table hd hro bounded i room
        (CanonicalMergeOldWidth s) ⟨a,b⟩ base siteCode (smallQuery_eval _ _ _)
    | inr b =>
      rw [canonicalTemplateWireAt,canonicalSitePlace_work]
      exact rawCanonicalWorkAddress_eval k bound ambient site _ s.chain name inj cuts table hd hro bounded i room
        (CanonicalMergeOldWidth s) ⟨a,b⟩ base siteCode (smallQuery_eval _ _ _)

private def indexedConcat (k : ℕ) {A : Type} (emit : A → Transducer) : List A → Transducer
  | [] => ⟨smallQuery 0,smallQuery 0⟩
  | a::rest => indexedJoin k (emit a) (indexedConcat k emit rest)

private theorem indexedConcat_output (k : ℕ) {A : Type} (emit : A → Transducer)
    (t : Input) (i : ℕ) (room : i < (t.length+2)^k) (encode : A → List Bool) (xs : List A)
    (exact : ∀ a ∈ xs, indexedOutput k (emit a) t i = Input.ofList (encode a)) :
    indexedOutput k (indexedConcat k emit xs) t i = Input.ofList (xs.flatMap encode) := by
  induction xs with
  | nil =>
    apply Input.eq_of_read (by exact smallQuery_eval _ _ _)
    intro j
    have nil : (indexedOutput k (indexedConcat k emit []) t i).length = 0 := smallQuery_eval _ _ _
    rw [Input.read,dite_eq_right (by rw [nil]; omega)]
    rfl
  | cons a xs ih =>
    rw [indexedConcat,indexedJoin_output _ _ _ _ _ room,exact a (by simp),ih (fun b h => exact b (by simp [h])),
      Input.append_ofList,List.flatMap_cons]

private def catalystTemplateGate (k : ℕ) (wire : ℕ → Query) : GateCode → Transducer
  | .H a => indexedJoin k (indexedUnaryValue k (smallQuery 0)) (indexedUnaryValue k (wire a))
  | .S a => indexedJoin k (indexedUnaryValue k (smallQuery 1)) (indexedUnaryValue k (wire a))
  | .T a => indexedJoin k (indexedUnaryValue k (smallQuery 2)) (indexedUnaryValue k (wire a))
  | .cnot a b => indexedJoin k (indexedUnaryValue k (smallQuery 3))
      (indexedJoin k (indexedUnaryValue k (wire a)) (indexedUnaryValue k (wire b)))
  | .fanout a ports => indexedJoin k (indexedUnaryValue k (smallQuery 4))
      (indexedJoin k (indexedUnaryValue k (wire a)) (indexedJoin k (indexedUnaryValue k (smallQuery ports.length))
        (indexedConcat k (indexedUnaryValue k ∘ wire) ports)))

private theorem catalystTemplateGate_output (k : ℕ) (wire : ℕ → Query) (g : GateCode)
    (t : Input) (i : ℕ) (room : i < (t.length+2)^k) :
    indexedOutput k (catalystTemplateGate k wire g) t i = Input.ofList (putGate (g.mapWires fun a => (wire a).eval t i)) := by
  cases g <;> simp only [catalystTemplateGate,indexedJoin_output _ _ _ _ _ room,indexedUnaryValue_output _ _ _ _ room,
    smallQuery_eval,Input.append_ofList,putGate,GateCode.mapWires,putList,List.length_map,List.flatMap_map,
    List.append_assoc,Function.comp_def]
  case fanout a ports =>
    rw [indexedConcat_output _ _ _ _ room (fun b => putNat ((wire b).eval t i)) ports
      (fun b _ => indexedUnaryValue_output _ _ _ _ room),Input.append_ofList]
    simp only [Input.append_ofList]

/-- The actual native gates of a fixed-arity and fixed-time template row.
No clock list or wire map is read from the operand. -/
@[no_expose] def rawCanonicalTemplatePayload (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth ambient site : Query) (m clock : ℕ) : Transducer :=
  let wire := rawCanonicalTemplateWire k bound banks oldWidth retiredWidth ambient site m
  indexedConcat k (catalystTemplateGate k wire) (canonicalTemplateCodes m clock)

theorem rawCanonicalTemplatePayload_output (k bound : ℕ) (banks : Transducer)
    (oldWidth retiredWidth ambient site : Query) (m clock : ℕ) (t : Input) (i : ℕ) (room : i < (t.length+2)^k) :
    indexedOutput k (rawCanonicalTemplatePayload k bound banks oldWidth retiredWidth ambient site m clock) t i =
      Input.ofList (((canonicalTemplateCodes m clock).map fun g =>
        g.mapWires (fun a => (rawCanonicalTemplateWire k bound banks oldWidth retiredWidth ambient site m a).eval t i)).flatMap putGate) := by
  let f := rawCanonicalTemplateWire k bound banks oldWidth retiredWidth ambient site m
  rw [rawCanonicalTemplatePayload,indexedConcat_output _ _ _ _ room
    (fun g => putGate (g.mapWires fun a => (f a).eval t i)) _ (fun g _ => catalystTemplateGate_output k f g t i room)]
  simp only [List.flatMap_map,Function.comp_def,f]

end

end DepthReduction.Uniform.TerminalMergeReceiver

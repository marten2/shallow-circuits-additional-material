module

public import DepthReduction.Uniform.TerminalMergePrepWriteAmbientEmit
public import DepthReduction.Uniform.TerminalMergePrepWriteAmbientAction
public import DepthReduction.Uniform.SerializedCircuitSerial
public import DepthReduction.Uniform.ShorIntervalFrameDecode

/-! # Keep or shift physical work when combining emitted merge stages -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Circuit CircuitCode TerminalCompose TerminalInput TerminalSeedSerialize TerminalNamedCut
  SerializedScan SerializedCircuitSerial TerminalSerializedChain Paper.Composition ShorParityEmit

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- All wire indices keep their values. Replace only the declared width. -/
@[no_expose] def prefixCircuitEmitter (m : Transducer) (w : Query) : Transducer :=
  (unaryStream w).append ((suffixSerializer (unary 0 1)).comp m)

theorem prefixCircuitEmitter_output (m : Transducer) (w : Query) (t : Input)
    {n N : ℕ} (p : Program (Fin n)) (fits : n ≤ N)
    (bytes : m.output t = Input.ofList (encode p).bits) (wide : w.eval t 0 = N) :
    (prefixCircuitEmitter m w).output t = Input.ofList (encode (p.map (Layer.rename (Fin.castLEEmb fits)))).bits := by
  rw [prefixCircuitEmitter,Transducer.append_output,unaryStream_output,wide,Transducer.comp_output,bytes]
  rw [show (encode p).bits = putNat n ++ putList (putList putGate) (encode p).clocks from rfl,
    stripUnary_output,Input.append_ofList]
  change Input.ofList (putNat N ++ _) =
    Input.ofList (putNat N ++ putList (putList putGate) (encode (p.map (Layer.rename (Fin.castLEEmb fits)))).clocks)
  rw [encode_clock_prefix _ (fun _ => rfl) p]

/-- Recover the raw code of a typed read, preserving even noncanonical
ordering of fanout ports. -/
theorem decodedWidthSource (m : Transducer) (t : Input) {n : ℕ} (p : Program (Fin n))
    (decoded : read (m.output t).toList = some ⟨n,p⟩) :
    ∃ clocks : List (List GateCode), m.output t = Input.ofList (⟨n,clocks⟩ : CircuitCode).bits ∧
      (⟨n,clocks⟩ : CircuitCode).decode = some p := by
  cases e : parse (m.output t).toList with
  | none => simp [CircuitCode.read,e] at decoded
  | some c =>
    cases d : c.decode with
    | none => simp [CircuitCode.read,e,d] at decoded
    | some v =>
      have eq : (⟨c.width,v⟩ : Σ n, Program (Fin n)) = ⟨n,p⟩ := by
        simpa [CircuitCode.read,e,d] using decoded
      obtain ⟨hc,hs⟩ := Sigma.mk.inj_iff.mp eq
      subst n
      refine ⟨c.clocks,?_,d.trans (congrArg some (eq_of_heq hs))⟩
      exact (Input.ofList_toList _).symm.trans (congrArg Input.ofList (parse_bytes _ _ e))

theorem prefixCircuitEmitter_read (m : Transducer) (w : Query) (t : Input)
    {n N : ℕ} (p : Program (Fin n)) (fits : n ≤ N)
    (decoded : read (m.output t).toList = some ⟨n,p⟩) (wide : w.eval t 0 = N) :
    read ((prefixCircuitEmitter m w).output t).toList = some ⟨N,p.map (Layer.rename (Fin.castLEEmb fits))⟩ := by
  obtain ⟨clocks,bytes,code⟩ := decodedWidthSource m t p decoded
  rw [prefixCircuitEmitter,Transducer.append_output,unaryStream_output,wide,Transducer.comp_output,bytes]
  rw [show (⟨n,clocks⟩ : CircuitCode).bits = putNat n ++ putList (putList putGate) clocks from rfl,
    stripUnary_output,Input.append_ofList]
  change read (Input.ofList (⟨N,clocks⟩ : CircuitCode).bits).toList = _
  rw [Input.toList_ofList,read_bits]
  have lift := ShorIntervalSource.clocks_decode_rename (Fin.castLEEmb fits) id (fun _ => rfl) clocks p code
  have preserve : GateCode.mapWires id = id := funext fun g => by cases g <;> simp [GateCode.mapWires]
  simpa only [CircuitCode.decode,preserve,List.map_id_fun,id_eq,Option.map_some] using
    congrArg (Option.map (@Sigma.mk ℕ (fun k => Program (Fin k)) N)) lift

/-- A numerical prefix lift leaves the appended clean wires idle. -/
theorem prefixCircuit_logical {m n : ℕ} (h : m ≤ n) (p : Program (Fin m)) (ψ : Ket (Fin m)) :
    let L := writePrefixLayout m n h
    run (p.map (Layer.rename (Fin.castLEEmb h))) (relabel L (cleanInput ψ)) =
      relabel L (cleanInput (run p ψ)) := by
  let L := writePrefixLayout m n h
  change run (p.map (Layer.rename (Fin.castLEEmb h))) (relabel L (cleanInput ψ)) =
    relabel L (cleanInput (run p ψ))
  rw [← writePrefixEmbedding_eq_cast h,← Manuscript.Pair.map_rename_rename,← Manuscript.Pair.parallel_nil_eq,
    rename_run,logical_action]

/-- Extending a zero-work circuit to an even larger prefix preserves its
whole clean isometry. The unused final wires also remain zero. -/
theorem prefixCircuit_clean {n a N : ℕ} {S : Type} [Fintype S]
    (fits : n+a ≤ N) (num : S ≃ Fin a) (p : Program (Fin (n+a))) (ψ φ : Ket (Fin n))
    (exact : let L := (Equiv.sumCongr (Equiv.refl (Fin n)) num).trans finSumFinEquiv
      run p (relabel L (cleanInput ψ)) = relabel L (cleanInput φ)) :
    let A := writePrefixLayout n N (by omega)
    run (p.map (Layer.rename (Fin.castLEEmb fits))) (relabel A (cleanInput ψ)) =
      relabel A (cleanInput φ) := by
  simpa only [writePrefixEmbedding_eq_cast] using writePrefix_lift_action fits num p ψ φ exact

/-- The clean prefix ket is independent of the enumeration used for the
appended work wires. -/
theorem writePrefixLayout_numbered_clean {n a : ℕ} {S : Type} [Fintype S]
    (num : S ≃ Fin a) (ψ : Ket (Fin n)) :
    relabel (writePrefixLayout n (n+a) (by omega)) (cleanInput ψ) =
      relabel ((Equiv.sumCongr (Equiv.refl (Fin n)) num).trans finSumFinEquiv) (cleanInput ψ) := by
  let layout := writePrefixLayout n (n+a) (by omega)
  let numbered := (Equiv.sumCongr (Equiv.refl (Fin n)) num).trans finSumFinEquiv
  funext x
  have clean : (∀ q : Fin (n+a-n), x (layout (.inr q)) = false) ↔
      (∀ w : S, x (numbered (.inr w)) = false) := by
    rw [writePrefixClean_iff]
    constructor
    · intro zero w
      exact zero (numbered (.inr w)) (Nat.le_add_right n (num w).val)
    · intro zero q after
      let i : Fin a := ⟨q.val-n,by omega⟩
      have loc : numbered (.inr (num.symm i)) = q := by
        apply Fin.ext
        change n+(num (num.symm i)).val = q.val
        rw [Equiv.apply_symm_apply]
        change n+(q.val-n) = q.val
        omega
      exact loc ▸ zero (num.symm i)
  change relabel layout (cleanInput ψ) x = relabel numbered (cleanInput ψ) x
  simp only [relabel,cleanInput,Function.comp_apply]
  by_cases zero : ∀ q : Fin (n+a-n), x (layout (.inr q)) = false
  · rw [ite_eq_left zero,ite_eq_left (clean.mp zero)]
    apply congrArg ψ
    funext j
    exact congrArg x (Fin.ext rfl)
  · rw [ite_eq_right zero,ite_eq_right (mt clean.mpr zero)]

theorem writePrefixLayout_chain_clean {n : ℕ} (ss : List (TerminalChain.Step (Fin n)))
    (ψ : Ket (Fin n)) :
    relabel (writePrefixLayout n (n+privateWidth ss) (by omega)) (cleanInput ψ) =
      relabel (chainLayout ss) (cleanInput ψ) :=
  writePrefixLayout_numbered_clean (auxLayout ss) ψ

/-- Read the declared width of a serialized circuit. -/
@[no_expose] def declaredCircuitWidth (m : Transducer) : Query :=
  .reindex (queryThrough logicalWidthQuery m) (smallQuery 0)

theorem declaredCircuitWidth_eval (m : Transducer) (t : Input) {n : ℕ}
    (p : Program (Fin n)) (decoded : read (m.output t).toList = some ⟨n,p⟩) (i : ℕ) :
    (declaredCircuitWidth m).eval t i = n := by
  obtain ⟨clocks,bytes,_⟩ := decodedWidthSource m t p decoded
  change (queryThrough logicalWidthQuery m).eval t ((smallQuery 0).eval t i) = _
  rw [smallQuery_eval]
  change logicalWidthQuery.eval (m.output t) 0 = _
  rw [bytes]
  exact readFirstUnary _ _

/-- Use a common width that reuses the clean tail of each stage. -/
@[no_expose] def maximumCircuitWidth (m₁ m₂ : Transducer) : Query :=
  let w₁ := declaredCircuitWidth m₁
  let w₂ := declaredCircuitWidth m₂
  chooseQuery (lessQuery w₁ w₂) w₂ w₁

theorem maximumCircuitWidth_eval (m₁ m₂ : Transducer) (t : Input) {w₁ w₂ : ℕ}
    (p : Program (Fin w₁)) (q : Program (Fin w₂))
    (first : read (m₁.output t).toList = some ⟨w₁,p⟩)
    (second : read (m₂.output t).toList = some ⟨w₂,q⟩) (i : ℕ) :
    (maximumCircuitWidth m₁ m₂).eval t i = max w₁ w₂ := by
  have a := declaredCircuitWidth_eval m₁ t p first i
  have b := declaredCircuitWidth_eval m₂ t q second i
  rw [maximumCircuitWidth,chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
    lessQuery_eval,a,b]
  by_cases lt : w₁ < w₂
  · simp [lt,max_eq_right lt.le]
  · simp [lt,max_eq_left (Nat.le_of_not_gt lt)]

/-- Join two stages on the common prefix, with a reusable zero-work tail. -/
@[no_expose] def maximumSerialCircuitEmitter (m₁ m₂ : Transducer) : Transducer :=
  let w := maximumCircuitWidth m₁ m₂
  serialGen (prefixCircuitEmitter m₁ w) (prefixCircuitEmitter m₂ w)

theorem maximumSerialCircuitEmitter_read (m₁ m₂ : Transducer) (t : Input) {w₁ w₂ : ℕ}
    (p : Program (Fin w₁)) (q : Program (Fin w₂))
    (first : read (m₁.output t).toList = some ⟨w₁,p⟩)
    (second : read (m₂.output t).toList = some ⟨w₂,q⟩) :
    let N := max w₁ w₂
    read ((maximumSerialCircuitEmitter m₁ m₂).output t).toList =
      some ⟨N,p.map (Layer.rename (Fin.castLEEmb (le_max_left w₁ w₂))) ++
        q.map (Layer.rename (Fin.castLEEmb (le_max_right w₁ w₂)))⟩ := by
  let w := maximumCircuitWidth m₁ m₂
  have wide : w.eval t 0 = max w₁ w₂ := maximumCircuitWidth_eval m₁ m₂ t p q first second 0
  have pRead := prefixCircuitEmitter_read m₁ w t p (le_max_left w₁ w₂) first wide
  have qRead := prefixCircuitEmitter_read m₂ w t q (le_max_right w₁ w₂) second wide
  exact serialGen_read (prefixCircuitEmitter m₁ w) (prefixCircuitEmitter m₂ w) t (max w₁ w₂)
    (p.map (Layer.rename (Fin.castLEEmb (le_max_left w₁ w₂))))
    (q.map (Layer.rename (Fin.castLEEmb (le_max_right w₁ w₂)))) pRead qRead

/-- Padding depends only on the given byte stream and new width. -/
theorem prefixCircuitEmitter_congr (m m' : Transducer) (w w' : Query) (t t' : Input)
    (bytes : m.output t = m'.output t') (width : w.eval t 0 = w'.eval t' 0) :
    (prefixCircuitEmitter m w).output t = (prefixCircuitEmitter m' w').output t' := by
  simp only [prefixCircuitEmitter,Transducer.append_output,Transducer.comp_output,unaryStream_output,bytes,width]

theorem declaredCircuitWidth_congr (m m' : Transducer) (t t' : Input)
    (bytes : m.output t = m'.output t') (i i' : ℕ) :
    (declaredCircuitWidth m).eval t i = (declaredCircuitWidth m').eval t' i' := by
  simp only [declaredCircuitWidth,Query.eval,smallQuery_eval]
  change logicalWidthQuery.eval (m.output t) 0 = logicalWidthQuery.eval (m'.output t') 0
  rw [bytes]

theorem serialGen_congr (l r l' r' : Transducer) (t t' : Input)
    (left : l.output t = l'.output t') (right : r.output t = r'.output t') :
    (serialGen l r).output t = (serialGen l' r').output t' := by
  simp only [serialGen,Transducer.comp_output,Transducer.append_output,left,right]

theorem maximumSerialCircuitEmitter_congr (l r l' r' : Transducer) (t t' : Input)
    (left : l.output t = l'.output t') (right : r.output t = r'.output t') :
    (maximumSerialCircuitEmitter l r).output t = (maximumSerialCircuitEmitter l' r').output t' := by
  have same : (maximumCircuitWidth l r).eval t 0 = (maximumCircuitWidth l' r').eval t' 0 := by
    rw [maximumCircuitWidth,maximumCircuitWidth,
      chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
      chooseQuery_eval _ _ _ _ _ (by rw [lessQuery_eval]; exact Bool.toNat_le _),
      lessQuery_eval,lessQuery_eval,declaredCircuitWidth_congr l l' t t' left 0 0,
      declaredCircuitWidth_congr r r' t t' right 0 0]
  exact serialGen_congr _ _ _ _ _ _ (prefixCircuitEmitter_congr _ _ _ _ _ _ left same)
    (prefixCircuitEmitter_congr _ _ _ _ _ _ right same)

/-- Replacing the unary width header preserves raw row order and bytes. -/
theorem prefixCircuitEmitter_coded (m : Transducer) (w : Query) (t : Input)
    (c : CircuitCode) (bytes : m.output t = Input.ofList c.bits) :
    (prefixCircuitEmitter m w).output t = Input.ofList (⟨w.eval t 0,c.clocks⟩ : CircuitCode).bits := by
  rw [prefixCircuitEmitter,Transducer.append_output,unaryStream_output,Transducer.comp_output,bytes]
  rw [show c.bits = putNat c.width ++ putList (putList putGate) c.clocks from rfl,
    stripUnary_output,Input.append_ofList]
  rfl

theorem declaredCircuitWidth_coded (m : Transducer) (t : Input) (c : CircuitCode)
    (bytes : m.output t = Input.ofList c.bits) (i : ℕ) :
    (declaredCircuitWidth m).eval t i = c.width := by
  change (queryThrough logicalWidthQuery m).eval t ((smallQuery 0).eval t i) = _
  rw [smallQuery_eval]
  change logicalWidthQuery.eval (m.output t) 0 = _
  rw [bytes]
  exact readFirstUnary _ _

theorem maximumSerialCircuitEmitter_eq (m₁ m₂ : Transducer) :
    maximumSerialCircuitEmitter m₁ m₂ =
      let w := maximumCircuitWidth m₁ m₂
      serialGen (prefixCircuitEmitter m₁ w) (prefixCircuitEmitter m₂ w) := by
  rw [maximumSerialCircuitEmitter]

end

end DepthReduction.Uniform.TerminalMergeReceiver

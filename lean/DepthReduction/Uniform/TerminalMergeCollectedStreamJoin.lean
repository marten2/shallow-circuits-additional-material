module

public import DepthReduction.Uniform.TerminalMergeExitSourceBytes
public import DepthReduction.Uniform.SerializedCircuitSerial

/-! # Write two native streams on a shared wire prefix

The machines are restarted to read their headers before any bit is
written. Payload emission restarts each machine in order. The join
holds one live machine state and the scalar header fields.
-/

@[expose] public section

namespace DepthReduction.Uniform.CollectedStream

open Circuit CircuitCode TransferExecutor ExitCompile ExitCompile.ByteJoin
open TerminalMergeReceiver.ExitBytes (Writer complete)

inductive HeaderScan where
  | width (value : ℕ)
  | depth (width value : ℕ)

def headerBit (s : HeaderScan) (b : Bool) : Sum (ℕ × ℕ) HeaderScan :=
  match s,b with
  | .width w,true => .inr (.width (w+1))
  | .width w,false => .inr (.depth w 0)
  | .depth w d,true => .inr (.depth w (d+1))
  | .depth w d,false => .inl (w,d)

def headerParse : List Bool → HeaderScan → Option (ℕ × ℕ)
  | [],_ => none
  | b::bs,s => match headerBit s b with
    | .inl p => some p
    | .inr t => headerParse bs t

private theorem parseDepth (w d acc : ℕ) (bs : List Bool) :
    headerParse (putNat d ++ bs) (.depth w acc) = some (w,acc+d) := by
  induction d generalizing acc with
  | zero => simp [putNat,headerParse,headerBit]
  | succ d ih =>
    rw [putNat,List.replicate_succ,List.cons_append,List.cons_append]
    change headerParse (putNat d ++ bs) (.depth w (acc+1)) = some (w,acc+(d+1))
    rw [ih]
    congr 2
    omega

private theorem parseWidth (w acc d : ℕ) (bs : List Bool) :
    headerParse (putNat w ++ putNat d ++ bs) (.width acc) = some (acc+w,d) := by
  induction w generalizing acc with
  | zero => simpa [putNat,headerParse,headerBit] using parseDepth acc d 0 bs
  | succ w ih =>
    rw [putNat,List.replicate_succ,List.cons_append,List.cons_append,List.cons_append]
    change headerParse (putNat w ++ putNat d ++ bs) (.width (acc+1)) = some (acc+(w+1),d)
    rw [ih]
    congr 2
    omega

theorem headerParse_code (p : CircuitCode) :
    headerParse p.bits (.width 0) = some (p.width,p.clocks.length) := by
  rw [bits_header_payload,header]
  simpa only [Nat.zero_add] using parseWidth p.width 0 p.clocks.length (payload p)

def headerScanStep {S : Type} (write : S → Option (Option Bool × S)) :
    HeaderScan × S → Call (HeaderScan × S)
  | (head,s) =>
    match write s with
    | none => .stuck
    | some (none,t) => .continue (head,t)
    | some (some b,t) =>
      match headerBit head b with
      | .inl (w,d) => .return (Nat.pair w d)
      | .inr next => .continue (next,t)

theorem headerScan_exact {S : Type} (write : S → Option (Option Bool × S))
    {a b : S} {out : List Bool} (trace : ByteJoin.Writes write a out b)
    (mode : HeaderScan) (w d : ℕ) (parsed : headerParse out mode = some (w,d)) :
    CallRuns (headerScanStep write) (mode,a) (Nat.pair w d) := by
  induction trace generalizing mode with
  | stop => cases parsed
  | @more cur next last tail bit h _ ih =>
    cases bit with
    | none => exact .more (by simp only [headerScanStep,h]) (ih mode parsed)
    | some value =>
      simp only [Option.toList,List.singleton_append,headerParse] at parsed
      cases move : headerBit mode value with
      | inl pair =>
        obtain rfl := Option.some.inj (by simpa only [move] using parsed : some pair = some (w,d))
        exact .ret (by simp only [headerScanStep,h,move])
      | inr mode' => exact .more (by simp only [headerScanStep,h,move]) (ih mode' (by simpa only [move] using parsed))

def headerHandler (src : Writer) : Handler Unit (HeaderScan × src.State) :=
  ⟨fun _ => (.width 0,src.start),headerScanStep src.step⟩

theorem headerHandler_exact (src : Writer) (p : CircuitCode) (trace : complete src p.bits) :
    CallRuns (headerHandler src).step ((headerHandler src).start ()) (Nat.pair p.width p.clocks.length) := by
  obtain ⟨_,out,_⟩ := trace
  exact headerScan_exact src.step out _ _ _ (headerParse_code p)

def prefixLen (w d : ℕ) := (header w d).length

def serialCode (p q : CircuitCode) : CircuitCode :=
  ⟨max p.width q.width, p.clocks ++ q.clocks⟩

abbrev Payload (a b : Writer) := ByteJoin.State a.State b.State

def serialPayload (a b : Writer) (q : ℕ × ℕ) :=
  ByteJoin.next a.step b.step b.start (prefixLen q.1 q.2)

def serialBody (a b : Writer) (p q : ℕ × ℕ) : Writer :=
  let step := serialPayload a b q
  let start := ByteJoin.State.first (B := b.State) (prefixLen p.1 p.2) a.start
  ⟨HeaderState (Payload a b),.width (max p.1 q.1),withHeaderStep (p.2+q.2) step start⟩

/-- Each header is obtained from the corresponding emitted bytes. The
pair of scalars is data from the producer, never advice from the caller. -/
def serialWriter (a b : Writer) : Writer :=
  let body := fun p q => serialBody a b p.unpair q.unpair
  ⟨_,.start,TerminalMergeReceiver.ExitStart.tick (headerHandler a) (headerHandler b) () ()
    (fun p q => (body p q).step) (fun p q => (body p q).start)⟩

theorem serialBody_complete (a b : Writer) (p q : CircuitCode)
    (ha : complete a p.bits) (hb : complete b q.bits) :
    complete (serialBody a b (p.width,p.clocks.length) (q.width,q.clocks.length)) (serialCode p q).bits := by
  obtain ⟨a₁,pa,doneA⟩ := ha
  obtain ⟨b₁,pb,doneB⟩ := hb
  let skipA := prefixLen p.width p.clocks.length
  let skipB := prefixLen q.width q.clocks.length
  let depth := p.clocks.length+q.clocks.length
  have joined := ByteJoin.joined a.step b.step pa doneA pb skipA skipB
  have exact_ : (serialCode p q).bits = header (max p.width q.width) depth ++ (p.bits.drop skipA ++ q.bits.drop skipB) := by
    rw [bits_header_payload]
    have hp : p.bits.drop skipA = payload p := payload_drop p
    have hq : q.bits.drop skipB = payload q := payload_drop q
    rw [hp,hq]
    simp only [serialCode,List.length_append,depth,payload,List.flatMap_append]
  rw [exact_]
  refine ⟨.payload (.second (skipB-q.bits.length) b₁),?_,?_⟩
  · exact withHeader_writes _ _ _ joined
  · exact withHeader_done depth (serialPayload a b (q.width,q.clocks.length))
      (.first skipA a.start) (.second (skipB-q.bits.length) b₁)
      (joined_done a.step b.step b.start b₁ (skipB-q.bits.length) skipB doneB)

theorem serialWriter_complete (a b : Writer) (p q : CircuitCode)
    (ha : complete a p.bits) (hb : complete b q.bits) :
    complete (serialWriter a b) (serialCode p q).bits := by
  let body := fun x y : ℕ => serialBody a b x.unpair y.unpair
  let v := Nat.pair p.width p.clocks.length
  let w := Nat.pair q.width q.clocks.length
  have ea := headerHandler_exact a p ha
  have eb := headerHandler_exact b q hb
  have h : complete (body v w) (serialCode p q).bits := by
    simpa only [body,v,w,Nat.unpair_pair] using serialBody_complete a b p q ha hb
  obtain ⟨last,tr,done⟩ := h
  refine ⟨.write v w last,TerminalMergeReceiver.ExitStart.writes_exact
    (headerHandler a) (headerHandler b) () () (fun x y => (body x y).step) (fun x y => (body x y).start)
    ea eb tr,?_⟩
  change Option.map _ ((body v w).step last) = none
  rw [done,Option.map_none]

private theorem code_of_read {bs : List Bool} {w : ℕ} {p : Program (Fin w)} (h : read bs = some ⟨w,p⟩) :
    ∃ c : CircuitCode, c.width = w ∧ c.bits = bs ∧ (CircuitCode.mk w c.clocks).decode = some p := by
  cases h₁ : parse bs with
  | none => simp [CircuitCode.read,h₁] at h
  | some c =>
    have bytes := SerializedCircuitSerial.parse_bytes bs c h₁
    rw [bytes,read_bits] at h
    cases h₂ : c.decode with
    | none => simp [h₂] at h
    | some q =>
      simp only [h₂,Option.map_some,Option.some.injEq,Sigma.mk.injEq] at h
      obtain ⟨eq, e⟩ := h
      subst w
      exact ⟨c,rfl,bytes.symm,by simpa only [CircuitCode.decode] using h₂.trans (congrArg some (eq_of_heq e))⟩

/-- Padding a source stream uses the same native wire ordinals. The
new width is at least both component widths. -/
theorem serial_read_on (a b : Writer) {wa wb : ℕ} (p : Program (Fin wa)) (q : Program (Fin wb))
    (xa xb : List Bool) (ha : complete a xa) (hb : complete b xb)
    (pa : read xa = some ⟨wa,p⟩) (pb : read xb = some ⟨wb,q⟩)
    (w : ℕ) (common : max wa wb = w) :
    let wp : wa ≤ w := common ▸ le_max_left wa wb
    let wq : wb ≤ w := common ▸ le_max_right wa wb
    ∃ bytes,
      complete (serialWriter a b) bytes ∧
        read bytes = some ⟨w,p.map (Layer.rename (Fin.castLEEmb wp)) ++
          q.map (Layer.rename (Fin.castLEEmb wq))⟩ := by
  intro wp wq
  obtain ⟨left,wl,la,ld⟩ := code_of_read pa
  obtain ⟨right,wr,rb,rd⟩ := code_of_read pb
  have quoted := serialWriter_complete a b left right (la.symm ▸ ha) (rb.symm ▸ hb)
  have readJoin := NativeJoin.read_joined left right ⟨w,[]⟩ wl wr rfl wp wq p q [] ld rd rfl
  change read (CircuitCode.mk w (left.clocks++right.clocks++[])).bits = _ at readJoin
  simp only [List.append_nil] at readJoin
  refine ⟨(serialCode left right).bits,quoted,?_⟩
  have eq : serialCode left right = CircuitCode.mk w (left.clocks++right.clocks) := by
    simp only [serialCode,wl,wr,common]
  exact eq ▸ readJoin

theorem serial_read (a b : Writer) {wa wb : ℕ} (p : Program (Fin wa)) (q : Program (Fin wb))
    (xa xb : List Bool) (ha : complete a xa) (hb : complete b xb)
    (pa : read xa = some ⟨wa,p⟩) (pb : read xb = some ⟨wb,q⟩) :
    let w := max wa wb
    ∃ bytes,
      complete (serialWriter a b) bytes ∧
        read bytes = some ⟨w,p.map (Layer.rename (Fin.castLEEmb (le_max_left ..))) ++
          q.map (Layer.rename (Fin.castLEEmb (le_max_right ..)))⟩ :=
  serial_read_on a b p q xa xb ha hb pa pb (max wa wb) rfl

end DepthReduction.Uniform.CollectedStream

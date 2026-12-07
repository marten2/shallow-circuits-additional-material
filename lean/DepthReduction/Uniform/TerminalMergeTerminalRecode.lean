module

public import DepthReduction.Uniform.TerminalMergeExitSourceBytes

/-! # Relocate a live native stream

The parser holds only the remaining clock, gate and fanout counts.
It copies structural unary fields and sends each wire ordinal to the
address service, one at a time. The source stream is never buffered.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.TerminalRecode

open Circuit CircuitCode TransferExecutor ExitCompile
open ExitCompile.ByteJoin (Writes)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

inductive Cursor where
  | width | depth | clock (after : ℕ) | tag (c g : ℕ)
  | primary (c g tag : ℕ) | target (c g : ℕ)
  | fanCount (c g : ℕ) | fanTarget (c g after : ℕ) | done
  deriving DecidableEq

def clocks : ℕ → Cursor
  | 0 => .done
  | c+1 => .clock c

def gates (c : ℕ) : ℕ → Cursor
  | 0 => clocks c
  | g+1 => .tag c g

def targets (c g : ℕ) : ℕ → Cursor
  | 0 => gates c g
  | t+1 => .fanTarget c g t

/-- Left values are structure fields. Right values are wire ordinals. -/
def action (old live : ℕ) (stage : Cursor) (v : ℕ) : Cursor × Sum ℕ ℕ :=
  match stage with
  | .width => (.depth,.inl (live+(v-old)))
  | .depth => (clocks v,.inl v)
  | .clock c => (gates c v,.inl v)
  | .tag c g => (.primary c g v,.inl v)
  | .primary c g tag =>
    (if tag < 3 then gates c g else if tag = 3 then .target c g else .fanCount c g,.inr v)
  | .target c g => (gates c g,.inr v)
  | .fanCount c g => (targets c g v,.inl v)
  | .fanTarget c g after => (targets c g after,.inr v)
  | .done => (.done,.inl 0)

inductive State (S Q : Type) where
  | read (stage : Cursor) (value : ℕ) (s : S)
  | address (after : Cursor) (s : S) (q : Q)
  | output (after : Cursor) (s : S) (value : ℕ)

def resolved (addr : Handler ℕ Q) (after : Cursor) (v : Sum ℕ ℕ) (s : S) : State S Q :=
  match v with
  | .inl n => .output after s n
  | .inr n => .address after s (addr.start n)

def step {S Q : Type} (src : S → Option (Option Bool × S)) (addr : Handler ℕ Q)
    (old live : ℕ) : State S Q → Option (Option Bool × State S Q)
  | .read stage acc s =>
    if stage = .done then none else
    match src s with
    | none => none
    | some (none,t) => some (none,.read stage acc t)
    | some (some true,t) => some (none,.read stage (acc+1) t)
    | some (some false,t) =>
      let next := action old live stage acc
      some (none,resolved addr next.1 next.2 t)
  | .address after s q =>
    match addr.step q with
    | .continue t => some (none,.address after s t)
    | .return v => some (none,.output after s v)
    | .stuck => none
  | .output after s 0 => some (some false,.read after 0 s)
  | .output after s (v+1) => some (some true,.output after s v)

def writer (src : ExitBytes.Writer) {Q : Type} (addr : Handler ℕ Q) (old live : ℕ) : ExitBytes.Writer :=
  ⟨_,.read .width 0 src.start,step src.step addr old live⟩

section Writes

variable {S Q : Type} (src : S → Option (Option Bool × S)) (addr : Handler ℕ Q) (old live : ℕ)

local notation "route" => step src addr old live

/-- The suffix after the first unary delimiter is still in the live
source state. No length or byte sequence must be retained. -/
theorem scanNat {s t : S} {out : List Bool} (trace : Writes src s out t)
    (stage : Cursor) (running : stage ≠ .done) (acc v : ℕ) (tail : List Bool)
    (shape : out = putNat v ++ tail) :
    ∃ r, Writes src r tail t ∧
      let a := action old live stage (acc+v)
      Writes route (.read stage acc s) [] (resolved addr a.1 a.2 r) := by
  induction trace generalizing acc v with
  | stop => cases v <;> simp [putNat] at shape
  | @more s u t rest bit h ht ih =>
      cases bit with
      | none =>
        obtain ⟨r,left,right⟩ := ih acc v shape
        exact ⟨r,left,.more (s := .read stage acc s) (bit := none) (by simp [step,running,h]) right⟩
      | some b =>
        cases b with
        | false =>
          cases v with
          | zero =>
            have eq : rest = tail := by simpa [putNat] using shape
            refine ⟨u,eq ▸ ht,?_⟩
            apply Writes.more (s := State.read (Q := Q) stage acc s) (bit := none) _ (.stop _)
            simp [step,running,h]
          | succ v => simp [putNat,List.replicate_succ] at shape
        | true =>
          cases v with
          | zero => simp [putNat] at shape
          | succ v =>
            have eq : rest = putNat v ++ tail := by simpa [putNat,List.replicate_succ] using shape
            obtain ⟨r,left,right⟩ := ih (acc+1) v eq
            have same : acc+1+v = acc+(v+1) := by omega
            simp only [same] at right
            exact ⟨r,left,.more (s := .read stage acc s) (bit := none) (by simp [step,running,h]) right⟩

theorem emitNat (next : Cursor) (s : S) (v : ℕ) :
    Writes route (.output next s v) (putNat v) (.read next 0 s) := by
  induction v with
  | zero =>
    exact .more (s := State.output (Q := Q) next s 0) (bit := some false) rfl (.stop _)
  | succ v ih =>
    rw [putNat,List.replicate_succ]
    exact .more (s := State.output (Q := Q) next s (v+1)) (bit := some true) rfl ih

theorem emitAddress (next : Cursor) (s : S) {q : Q} {v : ℕ}
    (read : CallRuns addr.step q v) :
    Writes route (.address next s q) [] (.output next s v) := by
  induction read with
  | @ret q v h =>
    exact .more (s := State.address (S := S) next s q) (bit := none) (by simp [step,h]) (.stop _)
  | @more q t v h ht ih =>
    exact .more (s := State.address (S := S) next s q) (bit := none) (by simp [step,h]) ih

/-- One complete field, with a proof of the translated output number. -/
theorem field {s t : S} {stage next : Cursor} (running : stage ≠ .done)
    {v result : ℕ} {tail : List Bool} (trace : Writes src s (putNat v ++ tail) t)
    (kind : ∃ k, action old live stage v = (next,k) ∧
      match k with
      | .inl n => n = result
      | .inr q => CallRuns addr.step (addr.start q) result) :
    ∃ r, Writes src r tail t ∧ Writes route (.read stage 0 s) (putNat result) (.read next 0 r) := by
  obtain ⟨r,remain,path⟩ := scanNat src addr old live trace stage running 0 v tail rfl
  obtain ⟨k,eq,h⟩ := kind
  simp only [Nat.zero_add,eq] at path
  refine ⟨r,remain,?_⟩
  cases k with
  | inl n =>
    subst result
    exact path.append (emitNat src addr old live next r n)
  | inr n =>
    exact path.append ((emitAddress src addr old live next r h).append (emitNat src addr old live next r result))

/-- A proof of one grammar segment. Reading it leaves the unread suffix
of the original stream available for the next segment. -/
structure Follows (before after : Cursor) (input output : List Bool) : Prop where
  consume : ∀ {s t tail}, Writes src s (input++tail) t →
    ∃ r, Writes src r tail t ∧ Writes route (.read before 0 s) output (.read after 0 r)

theorem Follows.empty (before : Cursor) : Follows src addr old live before before [] [] :=
  ⟨fun trace => ⟨_,trace,.stop _⟩⟩

theorem Follows.append {a b c : Cursor} {x y u v : List Bool}
    (first : Follows src addr old live a b x y) (second : Follows src addr old live b c u v) :
    Follows src addr old live a c (x++u) (y++v) := by
  constructor
  intro s t tail trace
  rw [List.append_assoc] at trace
  obtain ⟨mid,rest,left⟩ := first.consume trace
  obtain ⟨last,suffix,right⟩ := second.consume rest
  exact ⟨last,suffix,left.append right⟩

theorem fixedField {before after : Cursor} {v result : ℕ} (running : before ≠ .done)
    (mode : action old live before v = (after,.inl result)) :
    Follows src addr old live before after (putNat v) (putNat result) :=
  ⟨fun trace => field src addr old live running trace ⟨_,mode,rfl⟩⟩

theorem addressField {before after : Cursor} {v result : ℕ} (running : before ≠ .done)
    (mode : action old live before v = (after,.inr v))
    (read : CallRuns addr.step (addr.start v) result) :
    Follows src addr old live before after (putNat v) (putNat result) :=
  ⟨fun trace => field src addr old live running trace ⟨_,mode,read⟩⟩

section Format

variable {w : ℕ} (f : ℕ → ℕ)
variable (query : ∀ x < w, CallRuns addr.step (addr.start x) (f x))

local notation "follows" => Follows src addr old live
local notation "fixed" => fixedField src addr old live
local notation "wire" => addressField src addr old live

include query

theorem targetFields (c g : ℕ) (xs : List ℕ) (fit : ∀ x ∈ xs, x < w) :
    follows (targets c g xs.length) (gates c g) (xs.flatMap putNat)
      ((xs.map f).flatMap putNat) := by
  induction xs with
  | nil => exact Follows.empty src addr old live _
  | cons x xs ih =>
    have head : follows (.fanTarget c g xs.length) (targets c g xs.length)
        (putNat x) (putNat (f x)) :=
      wire (by simp) rfl (query x (fit x (List.mem_cons_self ..)))
    have tail := ih (fun y hy => fit y (List.mem_cons_of_mem _ hy))
    exact head.append src addr old live tail

theorem unaryGateFields (c g tag : ℕ) (simple : tag < 3) (x : Fin w) :
    follows (.tag c g) (gates c g) (putNat tag ++ putNat x.val)
      (putNat tag ++ putNat (f x.val)) := by
  have pre : follows (.tag c g) (.primary c g tag) (putNat tag) (putNat tag) :=
    fixed (by simp) rfl
  have main : follows (.primary c g tag) (gates c g) (putNat x.val) (putNat (f x.val)) :=
    wire (by simp) (by simp [action,simple]) (query x.val x.isLt)
  exact pre.append src addr old live main

theorem gateFields (c g : ℕ) (q : Gate (Fin w)) :
    follows (.tag c g) (gates c g) (putGate (GateCode.encode q))
      (putGate ((GateCode.encode q).mapWires f)) := by
  cases q with
  | H x => exact unaryGateFields src addr old live f query c g 0 (by decide) x
  | S x => exact unaryGateFields src addr old live f query c g 1 (by decide) x
  | T x => exact unaryGateFields src addr old live f query c g 2 (by decide) x
  | cnot x y ne =>
    have pre : follows (.tag c g) (.primary c g 3) (putNat 3) (putNat 3) :=
      fixed (by simp) rfl
    have main : follows (.primary c g 3) (.target c g) (putNat x.val) (putNat (f x.val)) :=
      wire (by simp) rfl (query x.val x.isLt)
    have last : follows (.target c g) (gates c g) (putNat y.val) (putNat (f y.val)) :=
      wire (by simp) rfl (query y.val y.isLt)
    simpa only [GateCode.encode,GateCode.mapWires,putGate,List.append_assoc] using
      pre.append src addr old live (main.append src addr old live last)
  | fanout x ts ne =>
    let xs := ((List.finRange w).filter (· ∈ ts)).map Fin.val
    have pre : follows (.tag c g) (.primary c g 4) (putNat 4) (putNat 4) :=
      fixed (by simp) rfl
    have main : follows (.primary c g 4) (.fanCount c g) (putNat x.val) (putNat (f x.val)) :=
      wire (by simp) rfl (query x.val x.isLt)
    have count : follows (.fanCount c g) (targets c g xs.length) (putNat xs.length) (putNat xs.length) :=
      fixed (by simp) rfl
    have fit (v : ℕ) (hv : v ∈ xs) : v < w := by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
      exact a.isLt
    have tail := targetFields src addr old live f query c g xs fit
    have result := pre.append src addr old live (main.append src addr old live
      (count.append src addr old live tail))
    simpa only [GateCode.encode,GateCode.mapWires,putGate,putList,xs,List.length_map,List.append_assoc] using result

def gateBytes {w : ℕ} (gs : List (Gate (Fin w))) : List Bool :=
  gs.flatMap (fun x => putGate (GateCode.encode x))

def routedGateBytes {w : ℕ} (f : ℕ → ℕ) (gs : List (Gate (Fin w))) : List Bool :=
  gs.flatMap (fun x => putGate ((GateCode.encode x).mapWires f))

theorem gateListFields (c : ℕ) (gs : List (Gate (Fin w))) :
    follows (gates c gs.length) (clocks c) (gateBytes gs) (routedGateBytes f gs) := by
  induction gs with
  | nil => exact Follows.empty src addr old live _
  | cons q qs ih =>
    exact (gateFields src addr old live f query c qs.length q).append src addr old live ih

theorem clockFields (c : ℕ) (l : Layer (Fin w)) :
    follows (.clock c) (clocks c) (putList putGate (l.gates.map GateCode.encode))
      (putList putGate (l.gates.map (fun x => (GateCode.encode x).mapWires f))) := by
  have count : follows (.clock c) (gates c l.gates.length) (putNat l.gates.length) (putNat l.gates.length) :=
    fixed (by simp) rfl
  simpa only [putList,List.length_map,List.flatMap_map,gateBytes,routedGateBytes,Function.comp_def] using
    count.append src addr old live (gateListFields src addr old live f query c l.gates)

theorem clockListFields (p : Program (Fin w)) :
    follows (clocks p.length) .done ((encode p).clocks.flatMap (putList putGate))
      ((((encode p).clocks.map (List.map (GateCode.mapWires f)))).flatMap (putList putGate)) := by
  induction p with
  | nil => exact Follows.empty src addr old live .done
  | cons l p ih =>
    simpa only [CircuitCode.encode,List.map_cons,List.flatMap_cons,List.map_map,Function.comp_def,List.length_cons,clocks] using
      (clockFields src addr old live f query p.length l).append src addr old live ih

end Format

end Writes

def code {w : ℕ} (width : ℕ) (f : ℕ → ℕ) (p : Program (Fin w)) : CircuitCode :=
  ⟨width,(encode p).clocks.map (List.map (GateCode.mapWires f))⟩

theorem writer_complete (src : ExitBytes.Writer) {Q : Type} (addr : Handler ℕ Q)
    {w : ℕ} (old live : ℕ) (f : ℕ → ℕ) (p : Program (Fin w))
    (trace : ExitBytes.complete src (encode p).bits)
    (query : ∀ x < w, CallRuns addr.step (addr.start x) (f x)) :
    ExitBytes.complete (writer src addr old live) (code (live+(w-old)) f p).bits := by
  obtain ⟨last,path,_⟩ := trace
  let srcStep := src.step
  have head : Follows srcStep addr old live .width .depth (putNat w) (putNat (live+(w-old))) :=
    fixedField srcStep addr old live (by decide) rfl
  have depth : Follows srcStep addr old live .depth (clocks p.length)
      (putNat p.length) (putNat p.length) :=
    fixedField srcStep addr old live (by decide) rfl
  have parts := head.append srcStep addr old live
    (depth.append srcStep addr old live (clockListFields srcStep addr old live f query p))
  have all : Follows srcStep addr old live .width .done (encode p).bits (code (live+(w-old)) f p).bits := by
    simpa only [CircuitCode.bits,putList,code,CircuitCode.encode,List.length_map,List.append_assoc] using parts
  have original : Writes srcStep src.start ((encode p).bits++[]) last := by simpa only [List.append_nil] using path
  obtain ⟨r,_,written⟩ := all.consume original
  exact ⟨State.read .done 0 r,written,by simp [writer,step]⟩

theorem code_read {w v : ℕ} (f : ℕ → ℕ) (e : Fin w ↪ Fin v)
    (ports : ∀ x : Fin w, f x.val = (e x).val) (p : Program (Fin w)) :
    CircuitCode.read (code v f p).bits = some ⟨v,p.map (Layer.rename e)⟩ := by
  rw [CircuitCode.read_bits]
  have gates (gs : List (Gate (Fin w))) :
      (gs.map (fun x => (GateCode.encode x).mapWires f)).mapM (GateCode.decode v) =
        some (gs.map (Gate.rename e)) := by
    induction gs with
    | nil => rfl
    | cons q qs ih =>
      rw [List.map_cons,List.map_cons,List.mapM_cons,GateCode.decode_mapWires_encode _ _ ports,ih]
      rfl
  have clock (l : Layer (Fin w)) :
      decodeClock v (l.gates.map (fun x => (GateCode.encode x).mapWires f)) =
        some (l.rename e) := by
    unfold decodeClock
    rw [gates]
    have fits : (l.gates.map (Gate.rename e)).Pairwise (fun a b => Disjoint a.support b.support) := (l.rename e).disjoint
    simp [fits,Layer.rename]
  have levels (q : Program (Fin w)) :
      (q.map (fun l => l.gates.map (fun x => (GateCode.encode x).mapWires f))).mapM (decodeClock v) =
        some (q.map (Layer.rename e)) := by
    induction q with
    | nil => rfl
    | cons l q ih =>
      rw [List.map_cons,List.map_cons,List.mapM_cons,clock,ih]
      rfl
  change Option.map (fun q => (⟨v,q⟩ : Σ n, Program (Fin n))) ((code v f p).clocks.mapM (decodeClock v)) = _
  rw [show (code v f p).clocks = p.map (fun l => l.gates.map (fun x => (GateCode.encode x).mapWires f)) by
    simp only [code,CircuitCode.encode,List.map_map,Function.comp_def],levels]
  rfl


end DepthReduction.Uniform.TerminalMergeReceiver.TerminalRecode

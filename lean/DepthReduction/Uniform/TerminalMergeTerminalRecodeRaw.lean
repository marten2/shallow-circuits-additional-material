module

public import DepthReduction.Uniform.TerminalMergeTerminalRecode

/-! # Relocate any accepted native encoding

The output preserves raw gate order and raw fanout target order.
Validity comes from decoding the same input bytes.
-/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver.TerminalRecode

open Circuit CircuitCode TransferExecutor

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def wireIds : GateCode → List ℕ
  | .H q | .S q | .T q => [q]
  | .cnot c t => [c,t]
  | .fanout c ts => c::ts

private theorem decodeWire_bounds {w x : ℕ} {q : Fin w} (h : GateCode.decodeWire w x = some q) :
    x = q.val := by
  unfold GateCode.decodeWire at h
  split at h
  · exact congrArg Fin.val (Option.some.inj h)
  · cases h

private theorem decodeWires_eq {w : ℕ} {xs : List ℕ} {qs : List (Fin w)}
    (h : xs.mapM (GateCode.decodeWire w) = some qs) :
    xs = qs.map Fin.val := by
  induction xs generalizing qs with
  | nil =>
    change some [] = some qs at h
    cases h
    rfl
  | cons x xs ih =>
    cases h₀ : GateCode.decodeWire w x with
    | none => simp [List.mapM_cons,h₀] at h
    | some q =>
      cases h₁ : xs.mapM (GateCode.decodeWire w) with
      | none => simp [List.mapM_cons,h₀,h₁] at h
      | some ts =>
        rw [List.mapM_cons,h₀,h₁] at h
        change some (q::ts) = some qs at h
        cases h
        simp only [List.map_cons,List.cons.injEq]
        exact ⟨decodeWire_bounds h₀,ih h₁⟩

private theorem mapWire_transport {w v : ℕ} (f : ℕ → ℕ) (e : Fin w ↪ Fin v)
    (ports : ∀ i : Fin w, f i.val = (e i).val) (xs : List (Fin w)) :
    ((xs.map Fin.val).map f).mapM (GateCode.decodeWire v) = some (xs.map e) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.mapM_cons,ports,GateCode.decodeWire_val,ih]
    rfl

theorem gate_decode_relocate {w v : ℕ} (f : ℕ → ℕ) (e : Fin w ↪ Fin v)
    (ports : ∀ x : Fin w, f x.val = (e x).val) {g : GateCode} {q : Gate (Fin w)}
    (read : g.decode w = some q) :
    (∀ x ∈ wireIds g, x < w) ∧ (g.mapWires f).decode v = some (q.rename e) := by
  cases g with
  | H x | S x | T x =>
      cases h : GateCode.decodeWire w x with
      | none => simp [GateCode.decode,h] at read
      | some r =>
        have same := decodeWire_bounds h
        subst x
        simp [GateCode.decode,GateCode.decodeWire_val] at read
        first | subst q
        simp [wireIds,GateCode.mapWires,GateCode.decode,Gate.rename,ports,r.isLt]
  | cnot x y =>
    cases hx : GateCode.decodeWire w x with
    | none => simp [GateCode.decode,hx] at read
    | some c =>
      cases hy : GateCode.decodeWire w y with
      | none => simp [GateCode.decode,hx,hy] at read
      | some t =>
        have left := decodeWire_bounds hx
        have right := decodeWire_bounds hy
        subst x
        subst y
        by_cases no : c = t
        · simp [GateCode.decode,no] at read
        · simp [GateCode.decode,no] at read
          subst q
          simp [wireIds,GateCode.mapWires,GateCode.decode,Gate.rename,ports,
            c.isLt,t.isLt,e.injective.ne no]
  | fanout x xs =>
    cases hx : GateCode.decodeWire w x with
    | none => simp [GateCode.decode,hx] at read
    | some c =>
      cases hr : xs.mapM (GateCode.decodeWire w) with
      | none => simp [GateCode.decode,hx,hr] at read
      | some rs =>
        have left := decodeWire_bounds hx
        have right := decodeWires_eq hr
        rw [GateCode.decode,hx,hr] at read
        change (if h : c ∉ rs.toFinset then some (Gate.fanout c rs.toFinset h) else none) = some q at read
        by_cases no : c ∉ rs.toFinset
        · rw [dite_eq_left no] at read
          cases read
          subst x
          subst xs
          have legal : e c ∉ (rs.map e).toFinset := by
            simpa [List.mem_toFinset, List.mem_map, e.injective.eq_iff] using no
          have chart : (rs.map e).toFinset = rs.toFinset.map e := by
            ext k
            simp [List.mem_map,Finset.mem_map]
          constructor
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | inside
            · exact c.isLt
            obtain ⟨r,_,rfl⟩ := List.mem_map.mp inside
            exact r.isLt
          · rw [GateCode.mapWires,GateCode.decode,ports,GateCode.decodeWire_val,mapWire_transport f e ports]
            change (if h : e c ∉ (rs.map e).toFinset then some (Gate.fanout (e c)
              (rs.map e).toFinset h) else none) = some ((Gate.fanout c rs.toFinset no).rename e)
            rw [dite_eq_left legal]
            apply congrArg some
            simp only [Gate.rename]
            congr 1
        · rw [dite_eq_right no] at read
          cases read

def relocate (v : ℕ) (f : ℕ → ℕ) (c : CircuitCode) : CircuitCode :=
  ⟨v,c.clocks.map (List.map (GateCode.mapWires f))⟩

def WiresFit (c : CircuitCode) : Prop :=
  ∀ row ∈ c.clocks, ∀ g ∈ row, ∀ x ∈ wireIds g, x < c.width

theorem decoded_relocate {c : CircuitCode} {p : Program (Fin c.width)} {v : ℕ}
    (f : ℕ → ℕ) (e : Fin c.width ↪ Fin v)
    (ports : ∀ x : Fin c.width, f x.val = (e x).val)
    (valid : c.decode = some p) :
    WiresFit c ∧ (relocate v f c).decode = some (p.map (Layer.rename e)) := by
  let w := c.width
  have gates (row : List GateCode) (gs : List (Gate (Fin w)))
      (ok : row.mapM (GateCode.decode w) = some gs) :
      (∀ g ∈ row, ∀ x ∈ wireIds g, x < w) ∧
        (row.map (GateCode.mapWires f)).mapM (GateCode.decode v) = some (gs.map (Gate.rename e)) := by
    induction row generalizing gs with
    | nil =>
      change some [] = some gs at ok
      cases ok
      exact ⟨by simp,rfl⟩
    | cons g row ih =>
      cases h₀ : g.decode w with
      | none => simp [List.mapM_cons,h₀] at ok
      | some q =>
        cases h₁ : row.mapM (GateCode.decode w) with
        | none => simp [List.mapM_cons,h₀,h₁] at ok
        | some qs =>
          rw [List.mapM_cons,h₀,h₁] at ok
          change some (q::qs) = some gs at ok
          cases ok
          obtain ⟨frame,one⟩ := gate_decode_relocate f e ports h₀
          obtain ⟨rest,tail⟩ := ih qs h₁
          constructor
          · intro a ha x hx
            rcases List.mem_cons.mp ha with rfl | inside
            · exact frame x hx
            · exact rest a inside x hx
          · rw [List.map_cons,List.map_cons,List.mapM_cons,one,tail]
            rfl
  have clocks (row : List GateCode) (l : Layer (Fin w)) (h : decodeClock w row = some l) :
      (∀ g ∈ row, ∀ x ∈ wireIds g, x < w) ∧
        decodeClock v (row.map (GateCode.mapWires f)) = some (l.rename e) := by
    unfold decodeClock at h ⊢
    cases t : row.mapM (GateCode.decode w) with
    | none => simp [t] at h
    | some gs =>
      have ⟨fit,placed⟩ := gates row gs t
      constructor
      · exact fit
      · rw [t] at h
        change (if h : gs.Pairwise (fun a b => Disjoint a.support b.support)
          then some (⟨gs,h⟩ : Layer (Fin w)) else none) = some l at h
        split at h
        · cases h
          rw [placed]
          have legal : (gs.map (Gate.rename e)).Pairwise (fun a b => Disjoint a.support b.support) :=
            ((⟨gs,‹_›⟩ : Layer (Fin w)).rename e).disjoint
          simp [legal,Layer.rename]
        · cases h
  have schedule (rows : List (List GateCode)) (q : Program (Fin w))
      (ok : rows.mapM (decodeClock w) = some q) :
      (∀ row ∈ rows, ∀ g ∈ row, ∀ x ∈ wireIds g, x < w) ∧
        (rows.map (List.map (GateCode.mapWires f))).mapM (decodeClock v) =
          some (q.map (Layer.rename e)) := by
    induction rows generalizing q with
    | nil =>
      change some [] = some q at ok
      cases ok
      exact ⟨by simp,rfl⟩
    | cons row rest ih =>
      cases h₀ : decodeClock w row with
      | none => simp [List.mapM_cons,h₀] at ok
      | some l =>
        cases h₁ : rest.mapM (decodeClock w) with
        | none => simp [List.mapM_cons,h₀,h₁] at ok
        | some ls =>
          rw [List.mapM_cons,h₀,h₁] at ok
          change some (l::ls) = some q at ok
          cases ok
          obtain ⟨frame,one⟩ := clocks row l h₀
          obtain ⟨tailFit,tail⟩ := ih ls h₁
          constructor
          · intro x hx g hg a ha
            rcases List.mem_cons.mp hx with rfl | inside
            · exact frame g hg a ha
            · exact tailFit x inside g hg a ha
          · rw [List.map_cons,List.map_cons,List.mapM_cons,one,tail]
            rfl
  exact schedule c.clocks p valid

section Writer

variable {S Q : Type} (src : S → Option (Option Bool × S)) (addr : Handler ℕ Q)
variable (old live w : ℕ) (f : ℕ → ℕ)
variable (query : ∀ x < w, CallRuns addr.step (addr.start x) (f x))

local notation "follows" => Follows src addr old live
local notation "fixed" => fixedField src addr old live
local notation "wire" => addressField src addr old live

include query

theorem rawGateFields (c g : ℕ) (q : GateCode) (fit : ∀ x ∈ wireIds q, x < w) :
    follows (.tag c g) (gates c g) (putGate q) (putGate (q.mapWires f)) := by
  cases q with
  | H x | S x | T x =>
    have inside : x < w := fit x (by simp [wireIds])
    first
    | exact unaryGateFields src addr old live f query c g 0 (by decide) ⟨x,inside⟩
    | exact unaryGateFields src addr old live f query c g 1 (by decide) ⟨x,inside⟩
    | exact unaryGateFields src addr old live f query c g 2 (by decide) ⟨x,inside⟩
  | cnot x y =>
    have pre : follows (.tag c g) (.primary c g 3) (putNat 3) (putNat 3) :=
      fixed (by simp) rfl
    have main : follows (.primary c g 3) (.target c g) (putNat x) (putNat (f x)) :=
      wire (by simp) rfl (query x (fit x (by simp [wireIds])))
    have last : follows (.target c g) (gates c g) (putNat y) (putNat (f y)) :=
      wire (by simp) rfl (query y (fit y (by simp [wireIds])))
    simpa only [GateCode.mapWires,putGate,List.append_assoc] using
      pre.append src addr old live (main.append src addr old live last)
  | fanout x xs =>
    have pre : follows (.tag c g) (.primary c g 4) (putNat 4) (putNat 4) :=
      fixed (by simp) rfl
    have main : follows (.primary c g 4) (.fanCount c g) (putNat x) (putNat (f x)) :=
      wire (by simp) rfl (query x (fit x (by simp [wireIds])))
    have count : follows (.fanCount c g) (targets c g xs.length) (putNat xs.length) (putNat xs.length) :=
      fixed (by simp) rfl
    have inside : ∀ x ∈ xs, x < w := fun x hx => fit x (List.mem_cons_of_mem _ hx)
    have tail := targetFields src addr old live f query c g xs inside
    simpa only [GateCode.mapWires,putGate,putList,List.length_map,List.append_assoc] using
      pre.append src addr old live (main.append src addr old live (count.append src addr old live tail))

theorem rawGateListFields (c : ℕ) (gs : List GateCode) (fit : ∀ g ∈ gs, ∀ x ∈ wireIds g, x < w) :
    follows (gates c gs.length) (clocks c) (gs.flatMap putGate)
      ((gs.map (GateCode.mapWires f)).flatMap putGate) := by
  induction gs with
  | nil => exact Follows.empty src addr old live _
  | cons g gs ih =>
    have head := rawGateFields src addr old live w f query c gs.length g (fit g (by simp))
    exact head.append src addr old live (ih (fun g hg => fit g (List.mem_cons_of_mem _ hg)))

theorem rawClockFields (c : ℕ) (l : List GateCode) (fit : ∀ g ∈ l, ∀ x ∈ wireIds g, x < w) :
    follows (.clock c) (clocks c) (putList putGate l) (putList putGate (l.map (GateCode.mapWires f))) := by
  have count : follows (.clock c) (gates c l.length) (putNat l.length) (putNat l.length) :=
    fixed (by simp) rfl
  simpa only [putList,List.length_map] using
    count.append src addr old live (rawGateListFields src addr old live w f query c l fit)

theorem rawClockListFields (rows : List (List GateCode))
    (fit : ∀ row ∈ rows, ∀ g ∈ row, ∀ x ∈ wireIds g, x < w) :
    follows (clocks rows.length) .done (rows.flatMap (putList putGate))
      ((rows.map (List.map (GateCode.mapWires f))).flatMap (putList putGate)) := by
  induction rows with
  | nil => exact Follows.empty src addr old live .done
  | cons row rows ih =>
    have here := rawClockFields src addr old live w f query rows.length row (fit row (by simp))
    simpa only [List.length_cons,clocks,List.map_cons,List.flatMap_cons] using
      here.append src addr old live (ih (fun row hr => fit row (List.mem_cons_of_mem _ hr)))

end Writer

theorem writer_complete_raw (src : ExitBytes.Writer) {Q : Type} (addr : Handler ℕ Q)
    (old live : ℕ) (f : ℕ → ℕ) (c : CircuitCode)
    (trace : ExitBytes.complete src c.bits) (fit : WiresFit c)
    (query : ∀ x < c.width, CallRuns addr.step (addr.start x) (f x)) :
    ExitBytes.complete (writer src addr old live) (relocate (live+(c.width-old)) f c).bits := by
  obtain ⟨last,path,_⟩ := trace
  let srcStep := src.step
  have head : Follows srcStep addr old live .width .depth (putNat c.width) (putNat (live+(c.width-old))) :=
    fixedField srcStep addr old live (by decide) rfl
  have depth : Follows srcStep addr old live .depth (clocks c.clocks.length)
      (putNat c.clocks.length) (putNat c.clocks.length) :=
    fixedField srcStep addr old live (by decide) rfl
  have parts := head.append srcStep addr old live
    (depth.append srcStep addr old live (rawClockListFields srcStep addr old live c.width f query c.clocks fit))
  have all : Follows srcStep addr old live .width .done c.bits (relocate (live+(c.width-old)) f c).bits := by
    simpa only [CircuitCode.bits,putList,relocate,List.length_map,List.append_assoc] using parts
  have original : ExitCompile.ByteJoin.Writes srcStep src.start (c.bits++[]) last := by
    simpa only [List.append_nil] using path
  obtain ⟨r,_,written⟩ := all.consume original
  exact ⟨State.read .done 0 r,written,by simp [writer,step]⟩

/-- Reparse an accepted byte stream without requiring its fanout targets
to be in the canonical order produced by the typed encoder. -/
theorem accepted_code {bytes : List Bool} {w : ℕ} {p : Program (Fin w)}
    (h : read bytes = some ⟨w,p⟩) :
    ∃ rows, (CircuitCode.mk w rows).bits = bytes ∧ (CircuitCode.mk w rows).decode = some p := by
  cases parsed : parse bytes with
  | none => simp [CircuitCode.read,parsed] at h
  | some c =>
    have data := SerializedCircuitSerial.parse_bytes bytes c parsed
    rw [data,read_bits] at h
    cases decoded : c.decode with
    | none => simp [decoded] at h
    | some q =>
      simp only [decoded,Option.map_some,Option.some.injEq,Sigma.mk.injEq] at h
      obtain ⟨eq,e⟩ := h
      subst w
      have qeq : q = p := eq_of_heq e
      exact ⟨c.clocks,data.symm,by simpa only [CircuitCode.decode,qeq] using decoded⟩

/-- An executable output theorem for any accepted source byte stream.
The output decodes to the typed wire renaming of the actual input program. -/
theorem writer_complete_read_raw (src : ExitBytes.Writer) {Q : Type} (addr : Handler ℕ Q)
    {w : ℕ} (old live : ℕ) (f : ℕ → ℕ) (e : Fin w ↪ Fin (live+(w-old)))
    (ports : ∀ x : Fin w, f x.val = (e x).val)
    {input : List Bool} {p : Program (Fin w)}
    (trace : ExitBytes.complete src input) (accepted : read input = some ⟨w,p⟩)
    (query : ∀ x < w, CallRuns addr.step (addr.start x) (f x)) :
    ∃ output, ExitBytes.complete (writer src addr old live) output ∧
      read output = some ⟨live+(w-old),p.map (Layer.rename e)⟩ := by
  obtain ⟨rows,bytes,decode⟩ := accepted_code accepted
  let c : CircuitCode := ⟨w,rows⟩
  have ⟨fit,recode⟩ := decoded_relocate (c := c) f e ports decode
  refine ⟨(relocate (live+(w-old)) f c).bits,writer_complete_raw src addr old live f c (bytes.symm ▸ trace)
    fit query,?_⟩
  rw [read_bits,recode]
  rfl

end DepthReduction.Uniform.TerminalMergeReceiver.TerminalRecode

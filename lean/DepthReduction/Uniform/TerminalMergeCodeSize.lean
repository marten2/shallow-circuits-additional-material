module

public import DepthReduction.Uniform.CircuitEncoding
public import Batteries.Data.List.Lemmas

/-! # Count serialized circuit fields independently of physical wire width -/

@[expose] public section

namespace DepthReduction.Uniform.CircuitCode

open Circuit

/-- Count a wire occurrence each time it is written, including targets
repeated in a noncanonical fanout record. -/
def gateUnits : GateCode → ℕ
  | .H _ | .S _ | .T _ => 1
  | .cnot _ _ => 2
  | .fanout _ ts => ts.length+2

def clockUnits (gs : List GateCode) : ℕ := gs.length+1+(gs.map gateUnits).sum

def circuitUnits (c : CircuitCode) : ℕ := (c.clocks.map clockUnits).sum

theorem gateUnits_mapWires (f : ℕ → ℕ) (g : GateCode) : gateUnits (g.mapWires f) = gateUnits g := by
  cases g <;> simp [gateUnits,GateCode.mapWires]

theorem circuitUnits_mapWires (c : CircuitCode) (w : ℕ) (f : ℕ → ℕ) :
    circuitUnits ⟨w,c.clocks.map (List.map (GateCode.mapWires f))⟩ = circuitUnits c := by
  have mapped (clock : List GateCode) : clockUnits (clock.map (GateCode.mapWires f)) = clockUnits clock := by
    simp [clockUnits,List.map_map,Function.comp_def,gateUnits_mapWires]
  simp [circuitUnits,List.map_map,Function.comp_def,mapped]

theorem circuitUnits_rewidth (c : CircuitCode) (w : ℕ) :
    circuitUnits ⟨w,c.clocks⟩ = circuitUnits c := rfl

theorem circuitUnits_append (c d : CircuitCode) (w : ℕ) :
    circuitUnits ⟨w,c.clocks++d.clocks⟩ = circuitUnits c + circuitUnits d := by
  simp [circuitUnits]

private theorem putNat_length (v : ℕ) : (putNat v).length = v+1 := by simp [putNat]

private theorem sum_length_flatMap {A : Type} (f : A → List Bool) (xs : List A) :
    (xs.flatMap f).length = (xs.map (fun x => (f x).length)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,ih]

private theorem gateUnits_le (g : GateCode) : gateUnits g ≤ (putGate g).length := by
  cases g with
  | H _ | S _ | T _ | cnot _ _ => simp [gateUnits,putGate,putNat_length] <;> omega
  | fanout c ts => simp [gateUnits,putGate,putList,putNat_length]; omega

private theorem list_sum_mono {A : Type} (l : List A) (f g : A → ℕ) (hle : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (hle a (by simp)) (ih (fun x hx => hle x (by simp [hx])))

private theorem clockUnits_le (gs : List GateCode) : clockUnits gs ≤ (putList putGate gs).length := by
  simp only [clockUnits,putList,List.length_append,putNat_length,sum_length_flatMap]
  exact Nat.add_le_add_left (list_sum_mono _ _ _ (fun g _ => gateUnits_le g)) _

theorem circuitUnits_le_bits (c : CircuitCode) : circuitUnits c ≤ c.bits.length := by
  have body : c.bits.length = c.width+1+(c.clocks.length+1+(c.clocks.map (fun gs => (putList putGate gs).length)).sum) := by
    simp only [bits,putList,List.length_append,putNat_length,sum_length_flatMap]
  rw [body,circuitUnits]
  have sum := list_sum_mono c.clocks clockUnits (fun gs => (putList putGate gs).length) (fun gs _ => clockUnits_le gs)
  omega

private theorem decodeWire_present {w i : ℕ} (h : ∃ v, GateCode.decodeWire w i = some v) : i < w := by
  unfold GateCode.decodeWire at h
  split at h
  · assumption
  · simp at h

private theorem gateBytes_le (w : ℕ) (g : GateCode) (h : ∃ nat, g.decode w = some nat) :
    (putGate g).length ≤ (w+6)*gateUnits g := by
  cases g with
  | H i | S i | T i =>
    have hv : ∃ v, GateCode.decodeWire w i = some v := by
      cases hd : GateCode.decodeWire w i
      · simp [GateCode.decode,hd] at h
      · exact ⟨_,rfl⟩
    have := decodeWire_present hv
    simp [putGate,gateUnits,putNat_length]
    omega
  | cnot i j =>
    have hv (r : ℕ) (hr : r = i ∨ r = j) : ∃ v, GateCode.decodeWire w r = some v := by
      rcases hr with rfl | rfl <;> cases hd : GateCode.decodeWire w _ <;>
        try exact ⟨_,rfl⟩
      · simp [GateCode.decode,hd] at h
      · cases hi : GateCode.decodeWire w i <;> simp [GateCode.decode,hd,hi] at h
    have hi := decodeWire_present (hv i (.inl rfl))
    have hj := decodeWire_present (hv j (.inr rfl))
    simp [putGate,gateUnits,putNat_length]
    omega
  | fanout i ts =>
    cases hi : GateCode.decodeWire w i with
    | none => simp [GateCode.decode,hi] at h
    | some v =>
      cases ht : ts.mapM (GateCode.decodeWire w) with
      | none => simp [GateCode.decode,hi,ht] at h
      | some vs =>
        have head := decodeWire_present ⟨v,hi⟩
        have each : ∀ j ∈ ts, j < w := by
          intro j member
          have all := List.exists_mapM_eq_some_iff.mp ⟨vs,ht⟩ j member
          exact decodeWire_present all
        have sum : (ts.map (fun j => (putNat j).length)).sum ≤ ts.length*w := by
          have lt := list_sum_mono ts (fun j => (putNat j).length) (fun _ => w) (fun j mem =>
            by rw [putNat_length]; exact each j mem)
          simpa using lt
        simp only [putGate,putList,List.length_append,putNat_length,sum_length_flatMap,gateUnits]
        rw [Nat.mul_add]
        have hm : ts.length*w + ts.length ≤ (w+6)*ts.length := by
          calc
            _ = (w+1)*ts.length := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
        have total : (ts.map (fun x => x+1)).sum ≤ ts.length*w := by
          simpa only [putNat_length] using sum
        omega

private theorem clockBytes_le (w : ℕ) (gs : List GateCode) (h : ∃ l, decodeClock w gs = some l) :
    (putList putGate gs).length ≤ (w+6)*clockUnits gs := by
  cases e : gs.mapM (GateCode.decode w) with
  | none => simp [decodeClock,e] at h
  | some gates =>
    have all := List.exists_mapM_eq_some_iff.mp ⟨gates,e⟩
    have sum := list_sum_mono gs (fun g => (putGate g).length) (fun g => (w+6)*gateUnits g)
      (fun g mem => gateBytes_le w g (all g mem))
    have out : (gs.map (fun g => (w+6)*gateUnits g)).sum = (w+6)*(gs.map gateUnits).sum := by
      clear h e all sum
      induction gs with
      | nil => simp
      | cons g gs ih => simp [Nat.mul_add,ih]
    rw [out] at sum
    simp only [putList,List.length_append,putNat_length,sum_length_flatMap,clockUnits,Nat.mul_add]
    have big := Nat.le_mul_of_pos_left (gs.length+1) (show 0 < w+6 by omega)
    rw [Nat.mul_add] at big
    omega

/-- For a decodable code, each field occurrence costs at most a linear
factor in the declared width. This still prices repeated fanout targets. -/
theorem bits_le_circuitUnits (c : CircuitCode) {p : Program (Fin c.width)} (dec : c.decode = some p) :
    c.bits.length ≤ (c.width+7)*(circuitUnits c+2) := by
  have all := List.exists_mapM_eq_some_iff.mp (show ∃ out, c.clocks.mapM (decodeClock c.width) = some out from ⟨p,dec⟩)
  have sum := list_sum_mono c.clocks (fun gs => (putList putGate gs).length) (fun gs => (c.width+6)*clockUnits gs)
    (fun gs mem => clockBytes_le _ _ (all gs mem))
  have maps : (c.clocks.map (fun gs => (c.width+6)*clockUnits gs)).sum = (c.width+6)*circuitUnits c := by
    unfold circuitUnits
    generalize c.clocks = xs
    induction xs with
    | nil => simp
    | cons x xs ih => simp [Nat.mul_add,ih]
  have count : c.clocks.length ≤ circuitUnits c := by
    unfold circuitUnits
    generalize c.clocks = xs
    induction xs with
    | nil => rfl
    | cons gs xs ih => simp only [List.length_cons,List.map_cons,List.sum_cons,clockUnits]; omega
  rw [maps] at sum
  have body : c.bits.length = c.width+1+(c.clocks.length+1+(c.clocks.map (fun gs => (putList putGate gs).length)).sum) := by
    simp only [bits,putList,List.length_append,putNat_length,sum_length_flatMap]
  rw [body,Nat.mul_add,show c.width+7 = (c.width+6)+1 by omega,Nat.add_mul,one_mul]
  omega

end DepthReduction.Uniform.CircuitCode

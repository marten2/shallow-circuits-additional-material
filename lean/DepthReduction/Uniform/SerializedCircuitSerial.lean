module

public import DepthReduction.Uniform.ShorParityComposition
public import DepthReduction.Uniform.CircuitEncoding

/-! # Serial composition of validated circuit streams -/

@[expose] public section

namespace DepthReduction.Uniform.SerializedCircuitSerial

open Circuit CircuitCode ShorParityEmit

private theorem nat_bytes (bs : List Bool) (n : ℕ) (rest : List Bool)
    (h : getNat bs = some (n,rest)) : bs = putNat n ++ rest := by
  induction bs generalizing n rest with
  | nil => simp [getNat] at h
  | cons b bs ih =>
    cases b
    · simp [getNat] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    · cases e : getNat bs with
      | none => simp [getNat,e] at h
      | some qr =>
        obtain ⟨q,r⟩ := qr
        simp [getNat,e] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [ih _ _ e]
        simp [putNat,List.replicate_succ]

private theorem many_bytes {α : Type} (get : List Bool → Option (α × List Bool))
    (put : α → List Bool)
    (recover : ∀ bs a rest, get bs = some (a,rest) → bs = put a ++ rest)
    (k : ℕ) (bs : List Bool) (xs : List α) (rest : List Bool)
    (h : getMany get k bs = some (xs,rest)) : k = xs.length ∧ bs = xs.flatMap put ++ rest := by
  induction k generalizing bs xs rest with
  | zero =>
    simp [getMany] at h
    obtain ⟨rfl,rfl⟩ := h
    simp
  | succ k ih =>
    cases front : get bs with
    | none => simp [getMany,front] at h
    | some front' =>
      obtain ⟨x,tail⟩ := front'
      cases back : getMany get k tail with
      | none => simp [getMany,front,back] at h
      | some back' =>
        obtain ⟨ys,suffix⟩ := back'
        simp [getMany,front,back] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨count,bytes⟩ := ih _ _ _ back
        rw [recover _ _ _ front,bytes]
        simp [count,List.append_assoc]

private theorem list_bytes {α : Type} (get : List Bool → Option (α × List Bool))
    (put : α → List Bool)
    (recover : ∀ bs a rest, get bs = some (a,rest) → bs = put a ++ rest)
    (bs : List Bool) (xs : List α) (rest : List Bool)
    (h : getList get bs = some (xs,rest)) : bs = putList put xs ++ rest := by
  cases front : getNat bs with
  | none => simp [getList,front] at h
  | some front' =>
    obtain ⟨k,tail⟩ := front'
    have back : getMany get k tail = some (xs,rest) := by simpa [getList,front] using h
    obtain ⟨count,bytes⟩ := many_bytes get put recover _ _ _ _ back
    rw [nat_bytes _ _ _ front,bytes,count,putList,List.append_assoc]

private theorem gate_bytes (bs : List Bool) (g : GateCode) (rest : List Bool)
    (h : getGate bs = some (g,rest)) : bs = putGate g ++ rest := by
  cases front : getNat bs with
  | none => simp [getGate,front] at h
  | some front' =>
    obtain ⟨tag,tail⟩ := front'
    cases wire : getNat tail with
    | none => simp [getGate,front,wire] at h
    | some wire' =>
      obtain ⟨q,body⟩ := wire'
      rw [nat_bytes _ _ _ front,nat_bytes _ _ _ wire]
      have hr : (match tag with
          | 0 => some (GateCode.H q,body)
          | 1 => some (GateCode.S q,body)
          | 2 => some (GateCode.T q,body)
          | 3 => (getNat body).map (fun (t,rest) => (GateCode.cnot q t,rest))
          | 4 => (getList getNat body).map (fun (ts,rest) => (GateCode.fanout q ts,rest))
          | _ => none) = some (g,rest) := by
        simp only [getGate,front,wire,bind,Option.bind] at h
        cases tag with
        | zero => exact h
        | succ tag =>
          cases tag with
          | zero => exact h
          | succ tag =>
            cases tag with
            | zero => exact h
            | succ tag =>
              cases tag with
              | zero => cases hx : getNat body <;> simpa [hx,Option.map] using h
              | succ tag =>
                cases tag with
                | zero => cases hx : getList getNat body <;> simpa [hx,Option.map] using h
                | succ tag => exact h
      match tag with
      | 0 | 1 | 2 =>
        simp at hr
        obtain ⟨rfl,rfl⟩ := hr
        simp [putGate,List.append_assoc]
      | 3 =>
        cases dst : getNat body with
        | none => simp [dst] at hr
        | some dst' =>
          obtain ⟨target,suffix⟩ := dst'
          simp [dst] at hr
          obtain ⟨rfl,rfl⟩ := hr
          simp [nat_bytes _ _ _ dst,putGate,List.append_assoc]
      | 4 =>
        cases dst : getList getNat body with
        | none => simp [dst] at hr
        | some dst' =>
          obtain ⟨targets,suffix⟩ := dst'
          simp [dst] at hr
          obtain ⟨rfl,rfl⟩ := hr
          simp [list_bytes getNat putNat nat_bytes _ _ _ dst,putGate,List.append_assoc]
      | n+5 => simp at hr

theorem parse_bytes (bs : List Bool) (c : CircuitCode) (h : parse bs = some c) : bs = c.bits := by
  cases front : getNat bs with
  | none => simp [parse,front] at h
  | some front' =>
    obtain ⟨w,tail⟩ := front'
    cases rows : getList (getList getGate) tail with
    | none => simp [parse,front,rows] at h
    | some rows' =>
      obtain ⟨clocks,suffix⟩ := rows'
      cases suffix with
      | nil =>
        simp [parse,front,rows] at h
        subst c
        rw [nat_bytes _ _ _ front,list_bytes _ _ (list_bytes getGate putGate gate_bytes) _ _ _ rows]
        simp [bits]
      | cons b suffix => simp [parse,front,rows] at h

/-- Checked serial streams need only supply their typed decoded programs. -/
theorem serialGen_read (l r : Transducer) (t : Input) (w : ℕ) (p q : Program (Fin w))
    (hl : read (l.output t).toList = some ⟨w,p⟩) (hr : read (r.output t).toList = some ⟨w,q⟩) :
    read ((serialGen l r).output t).toList = some ⟨w,p++q⟩ := by
  have recover (m : Transducer) (s : Program (Fin w))
      (h : read (m.output t).toList = some ⟨w,s⟩) :
      ∃ c : CircuitCode, ∃ hc : c.width = w,
        m.output t = Input.ofList c.bits ∧ c.decode = some (hc ▸ s) := by
    cases e : parse (m.output t).toList with
    | none => simp [CircuitCode.read,e] at h
    | some c =>
      cases d : c.decode with
      | none => simp [CircuitCode.read,e,d] at h
      | some v =>
        have eq : (⟨c.width,v⟩ : Σ n, Program (Fin n)) = ⟨w,s⟩ := by simpa [CircuitCode.read,e,d] using h
        obtain ⟨hc,hs⟩ := Sigma.mk.inj_iff.mp eq
        refine ⟨c,hc,?_,?_⟩
        · exact (Input.ofList_toList _).symm.trans (congrArg Input.ofList (parse_bytes _ _ e))
        · rw [d]
          subst w
          exact congrArg some (eq_of_heq hs)
  obtain ⟨⟨wp,cp⟩,hp,pl,pd⟩ := recover l p hl
  obtain ⟨⟨wq,cq⟩,hq,ql,qd⟩ := recover r q hr
  change wp = w at hp
  change wq = w at hq
  subst wp wq
  rw [serialGen_output _ _ _ ⟨w,cp⟩ ⟨w,cq⟩ rfl pl ql,Input.toList_ofList,read_bits]
  change Option.map (@Sigma.mk ℕ (fun n => Program (Fin n)) w)
    ((cp++cq).mapM (decodeClock w)) = _
  change cp.mapM (decodeClock w) = some p at pd
  change cq.mapM (decodeClock w) = some q at qd
  rw [List.mapM_append,pd,qd]
  rfl

end DepthReduction.Uniform.SerializedCircuitSerial

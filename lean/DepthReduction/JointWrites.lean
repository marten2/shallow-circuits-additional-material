module

public import DepthReduction.PrivateLabels
public import DepthReduction.TerminalWrites

/-! # Simultaneous private and terminal writes at a pairing junction

A junction writes both new private copies and the terminal frame from its
predecessor. Contracting the two normalized Fourier bundles in the same
emitted phase bank forces both label vectors and retains its graph phase.
-/

@[expose] public section
namespace DepthReduction.Pairing.JointWrites
open Bank Junction Slots TerminalWrites

variable {A : Type*} [DecidableEq A]

/-- The hypotheses propagated to the next junction by the actual generator. -/
structure Valid (j : ℕ) (prev : Block A) : Prop where
  stage : PrevAt j prev
  native : ∀ z ∈ prev.outgoing, ∀ i, From nonterminal (z.2 i).expand
  ports : ∀ z ∈ prev.outputs, IsOutput z
  distinct : Function.Injective (port prev.outputs)
  fresh : TerminalWrites.Fresh prev.outputs

omit [DecidableEq A] in
theorem empty_valid : Valid 0 (⟨[],[],[]⟩ : Block A) := by
  refine ⟨?_,by simp,by simp,?_,by simp [TerminalWrites.Fresh]⟩
  · simp [PrevAt,writes,From,sum]
  · exact fun i => Fin.elim0 i

def adjacent (j : ℕ) (outer inner : A → Bool) (l r : Poly A) (prev : Frames A) :=
  makeBlock outer inner (number (2*j) l) (number (2*j+1) r) prev

theorem adjacent_valid (j : ℕ) (outer inner : A → Bool) (l r : Poly A) (prev : Frames A) :
    Valid (j+1) (adjacent j outer inner l r prev) := by
  let ls := number (2*j) l
  let rs := number (2*j+1) r
  refine ⟨block_at outer inner ls rs prev j (numbered_block j l (by omega))
    (numbered_block j r (by omega)),?_,block_support outer inner ls rs prev,
    numbered_injective outer inner l r (2*j) prev,block_fresh outer inner ls rs prev⟩
  intro z hz i
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hz
  exact right_fresh inner ls s i

private theorem native_agrees (xs : Outputs) (ports : ∀ z ∈ xs, IsOutput z) (v : Wire → Bool)
    (u : Fin xs.length → Bool) (w : Wire) (fixed : nonterminal w) : onPorts xs v u w = v w := by
  apply Function.extend_apply'
  rintro ⟨i,hi⟩
  obtain ⟨id,k,h⟩ := (ports _ (xs.get_mem i)).2
  change (xs.get i).2 = w at hi
  rw [←hi,h] at fixed
  exact fixed

private theorem row_fields (outer inner : A → Bool) (ls rs : List (OldSite A)) (prev : Block A)
    (j : ℕ) (valid : Valid j prev) (v : Wire → Bool) (u : Fin prev.outputs.length → Bool)
    {row : Row Wire} (hr : row ∈ (makeBlock outer inner ls rs prev.outgoing).rows) :
    eval row.label (onPorts prev.outputs v u) = eval row.label v ∧
    eval row.graphPhase (onPorts prev.outputs v u) = eval row.graphPhase v := by
  obtain ⟨rn,rg⟩ := Fourier.row_fixed outer inner ls rs prev.outgoing _ hr
  have nt (w : Wire) (hw : Fourier.fixed w) : nonterminal w := by cases w <;> trivial
  have preserved := native_agrees prev.outputs valid.ports v u
  refine ⟨?_,Fourier.eval_fixed rg v _ (fun w hw => preserved _ (nt _ hw))⟩
  have incoming (f : FrameTerm Wire) (hf : f ∈ row.incoming) : From nonterminal f.expand := by
    simp only [makeBlock,assembleBlock,List.mem_append] at hr
    rcases hr with (h|h)|h
    · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hf
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hm
      exact valid.native z hz k
    · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      contradiction
    · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      contradiction
  apply Fourier.eval_fixed (from_add (from_lit (nt _ rn)) (from_rows _ _ incoming)) v _ preserved

/-- Both sets of normalized Fourier coordinates are summed in the same
emitted bank, including the delayed terminal factor from the previous pair.
The previous pair may be empty, and the current pair may be padded. -/
theorem joint_bank (outer inner : A → Bool) (ls rs : List (OldSite A)) (prev : Block A)
    (j : ℕ) (valid : Valid j prev) (owners : ∀ s ∈ ls ++ rs, s.id.bank / 2 = j) (v : Wire → Bool)
    (out : Fourier.Target (makeBlock outer inner ls rs prev.outgoing).rows → Bool)
    (final : Fin prev.outputs.length → Bool) :
    let rows := (makeBlock outer inner ls rs prev.outgoing).rows
    let xs := prev.outputs
    let addr : Fourier.Target rows ↪ Wire := Function.Embedding.subtype _
    (∑ u : Fin xs.length → Bool, ∑ t : Fourier.Target rows → Bool,
      TerminalWrites.Fourier xs u final * (Junction.Fourier.kernel out t *
        phase (eval (Junction.compile rows ++ writes xs) (Fourier.vary rows (onPorts xs v u) t)))) =
      if out = Junction.Fourier.labels addr rows v ∧ final = label xs v then
        phase (Junction.Fourier.graph rows v) else 0 := by
  classical
  dsimp only
  let rows := (makeBlock outer inner ls rs prev.outgoing).rows
  let xs := prev.outputs
  let addr : Fourier.Target rows ↪ Wire := Function.Embedding.subtype _
  have row_eq (u : Fin xs.length → Bool) (r : Row Wire) (hr : r ∈ rows) :=
    row_fields outer inner ls rs prev j valid v u hr
  have graph_eq (u : Fin xs.length → Bool) : Junction.Fourier.graph rows (onPorts xs v u) = Junction.Fourier.graph rows v := by
    apply congrArg parity
    exact List.map_congr_left fun r hr => by rw [(row_eq u r hr).1,(row_eq u r hr).2]
  have labels_eq (u : Fin xs.length → Bool) : Junction.Fourier.labels addr rows (onPorts xs v u) = Junction.Fourier.labels addr rows v := by
    funext a
    apply congrArg parity
    exact List.map_congr_left fun r hr => by rw [(row_eq u r hr).1]
  change (∑ u : Fin xs.length → Bool, ∑ t : Fourier.Target rows → Bool,
    TerminalWrites.Fourier xs u final * (Junction.Fourier.kernel out t *
      phase (eval (Junction.compile rows ++ writes xs) (Fourier.vary rows (onPorts xs v u) t)))) = _
  have sx (u w : Bool) : phase (xor u w) = phase u * phase w := by
    cases u <;> cases w <;> norm_num [phase]
  have inner_sum (u : Fin xs.length → Bool) :
      (∑ t : Fourier.Target rows → Bool, Junction.Fourier.kernel out t *
        phase (eval (Junction.compile rows ++ writes xs) (Fourier.vary rows (onPorts xs v u) t))) =
      if out = Junction.Fourier.labels addr rows v then
        phase (Junction.Fourier.graph rows v) * phase (eval (writes xs) (onPorts xs v u)) else 0 := by
    calc
      _ = if out = Junction.Fourier.labels addr rows (onPorts xs v u) then
            phase (xor (Junction.Fourier.graph rows (onPorts xs v u)) (eval (writes xs) (onPorts xs v u))) else 0 :=
        Fourier.emitted_bank outer inner ls rs prev j valid.stage owners (onPorts xs v u) out
      _ = _ := by rw [labels_eq,graph_eq,sx]
  change _ = if out = Junction.Fourier.labels addr rows v ∧ final = label xs v then phase (Junction.Fourier.graph rows v) else 0
  simp only [← Finset.mul_sum,inner_sum]
  by_cases privateOk : out = Junction.Fourier.labels addr rows v
  · have fin := write_exact xs v final valid.distinct valid.fresh
    simp only [privateOk,ite_true,true_and]
    simp_rw [mul_left_comm (TerminalWrites.Fourier xs _ final)]
    rw [← Finset.mul_sum,fin]
    split <;> simp
  · simp [privateOk]

/-- The two families written by one actual bank, in their generated order. -/
structure JunctionBank where
  rows : List (Row Wire)
  outputs : Outputs

def JunctionBank.bank (b : JunctionBank) := Junction.compile b.rows ++ writes b.outputs

def layout (cut : ℕ → A → Bool) (k : ℕ) (prev : Block A) : List (Poly A) → List JunctionBank
  | [] => [⟨[],prev.outputs⟩]
  | [l] =>
    let b := makeBlock (cut k) (cut (k+1)) (number k l) [] prev.outgoing
    [⟨b.rows,prev.outputs⟩,⟨[],b.outputs⟩]
  | l :: r :: tail =>
    let b := makeBlock (cut k) (cut (k+1)) (number k l) (number (k+1) r) prev.outgoing
    ⟨b.rows,prev.outputs⟩ :: layout cut (k+2) b tail

theorem layout_banks (cut : ℕ → A → Bool) (k : ℕ) (prev : Block A) (ps : List (Poly A)) :
    (layout cut k prev ps).map JunctionBank.bank = emit cut k prev ps := by
  induction ps using List.twoStepInduction generalizing k prev with
  | nil => rfl
  | singleton l => rfl
  | cons_cons l r tail ih => simp only [layout,List.map_cons,emit,ih,JunctionBank.bank]

/-- All amplitudes include one normalized plus preparation and one Hadamard
per physical output in each of the two independent Fourier bundles. -/
def JunctionBank.Correct (b : JunctionBank) : Prop :=
  let addr : Fourier.Target b.rows ↪ Wire := Function.Embedding.subtype _
  ∀ (v : Wire → Bool) (out : Fourier.Target b.rows → Bool) (final : Fin b.outputs.length → Bool),
    (∑ u : Fin b.outputs.length → Bool, ∑ t : Fourier.Target b.rows → Bool,
      TerminalWrites.Fourier b.outputs u final * (Junction.Fourier.kernel out t *
        phase (eval b.bank (Fourier.vary b.rows (onPorts b.outputs v u) t)))) =
      if out = Junction.Fourier.labels addr b.rows v ∧ final = label b.outputs v then
        phase (Junction.Fourier.graph b.rows v) else 0

private theorem empty_correct (j : ℕ) (prev : Block A) (valid : Valid j prev) :
    JunctionBank.Correct ⟨[],prev.outputs⟩ := by
  intro v out final
  exact joint_bank (fun _ => false) (fun _ => false) [] [] prev j valid (by simp) v out final

private theorem numbered_correct (outer inner : A → Bool) (l r : Poly A) (j : ℕ) (prev : Block A)
    (valid : Valid j prev) : JunctionBank.Correct ⟨(adjacent j outer inner l r prev.outgoing).rows,prev.outputs⟩ := by
  intro v out final
  apply joint_bank _ _ _ _ _ j valid _ v out final
  intro s hs
  rcases List.mem_append.mp hs with h|h
  · exact numbered_block j l (by omega) s h
  · exact numbered_block j r (by omega) s h

private theorem layout_correct (cut : ℕ → A → Bool) (j : ℕ) (prev : Block A) (ps : List (Poly A))
    (valid : Valid j prev) : ∀ b ∈ layout cut (2*j) prev ps, b.Correct := by
  induction ps using List.twoStepInduction generalizing j prev with
  | nil =>
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact empty_correct _ _ valid
  | singleton l =>
    simp only [layout,List.mem_cons,List.not_mem_nil,or_false]
    rintro b (rfl|rfl)
    · exact numbered_correct _ _ l [] j prev valid
    · exact empty_correct (j+1) _ (adjacent_valid j _ _ l [] _)
  | cons_cons l r tail ih =>
    simp only [layout,List.mem_cons]
    rintro b (rfl|h)
    · exact numbered_correct _ _ l r j prev valid
    · apply ih (j+1) _ (adjacent_valid j (cut (2*j)) (cut (2*j+1)) l r prev.outgoing) _
      simpa only [adjacent,Nat.mul_add,Nat.mul_one] using h

/-- Every bank returned by the paper pairing compiler has a checked joint
Fourier contraction, including its write-only terminal bank. -/
theorem rewrite_writes (cut : ℕ → A → Bool) (ps : List (Poly A)) :
    let stages := layout cut 0 ⟨[],[],[]⟩ ps
    stages.map JunctionBank.bank = rewrite cut ps ∧ ∀ b ∈ stages, b.Correct :=
  ⟨layout_banks cut 0 _ ps,layout_correct cut 0 _ ps empty_valid⟩

private theorem unique_layout (cut : ℕ → A → Bool) (j : ℕ) (prev : Block A) (ps : List (Poly A)) :
    ∀ b ∈ layout cut j prev ps, (b.rows.flatMap Row.targets).Nodup := by
  induction ps using List.twoStepInduction generalizing j prev with
  | nil => simp [layout]
  | singleton l =>
    simp only [layout,List.mem_cons,List.not_mem_nil,or_false]
    rintro b (rfl|rfl)
    · exact Fourier.distinct_targets _ _ _ _ _ (numbered_ids l [] j)
    · simp
  | cons_cons l r tail ih =>
    simp only [layout,List.mem_cons]
    rintro b (rfl|h)
    · exact Fourier.distinct_targets _ _ _ _ _ (numbered_ids l r j)
    · exact ih _ _ b h

/-- The physical row and terminal addresses can be read directly from one
observed output word. A nonzero contraction forces every private target to
equal its row's corrected label and every terminal port to equal its frame. -/
theorem observed (cut : ℕ → A → Bool) (ps : List (Poly A)) (b : JunctionBank)
    (hb : b ∈ layout cut 0 ⟨[],[],[]⟩ ps) (v out : Wire → Bool) :
    let priv := out ∘ (Subtype.val : Fourier.Target b.rows → Wire)
    let final := out ∘ port b.outputs
    (∑ u : Fin b.outputs.length → Bool, ∑ t : Fourier.Target b.rows → Bool,
      TerminalWrites.Fourier b.outputs u final * (Junction.Fourier.kernel priv t *
        phase (eval b.bank (Fourier.vary b.rows (onPorts b.outputs v u) t)))) =
      if (∀ r ∈ b.rows, ∀ w ∈ r.targets, out w = eval r.label v) ∧
          (∀ z ∈ b.outputs, out z.2 = eval z.1.expand v) then
        phase (Junction.Fourier.graph b.rows v) else 0 := by
  let addr : Fourier.Target b.rows ↪ Wire := Function.Embedding.subtype _
  have uniq := unique_layout cut 0 ⟨[],[],[]⟩ ps b hb
  have hw (r) (hr : r ∈ b.rows) (w : Fourier.Target b.rows) (h : w.val ∈ r.targets) :=
    Fourier.value_of_owned b.rows v r hr w h uniq
  have same : out ∘ Subtype.val = Junction.Fourier.labels addr b.rows v ↔
      ∀ r ∈ b.rows, ∀ w ∈ r.targets, out w = eval r.label v := by
    constructor
    · intro h r hr w hwr
      let q : Fourier.Target b.rows := ⟨w,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,hr,hwr⟩)⟩
      exact (congrFun h q).trans (hw r hr q hwr)
    · intro h; funext w
      obtain ⟨r,hr,hwr⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp w.property)
      exact (h r hr w hwr).trans (hw r hr w hwr).symm
  have valid := (rewrite_writes cut ps).2 b hb
  have eq := valid v (out ∘ Subtype.val) (out ∘ port b.outputs)
  change _ = if (_ ∧ _) then _ else _
  rw [eq]
  apply if_congr _ rfl rfl
  exact and_congr same (supported_iff b.outputs v out)

end DepthReduction.Pairing.JointWrites

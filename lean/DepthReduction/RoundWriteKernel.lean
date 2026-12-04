module

public import DepthReduction.JointWrites
public import DepthReduction.CutKernel
public import DepthReduction.HiddenCuts

/-! # Contracting all write variables of one emitted pairing round

Each summation variable has a single physical address and a single writing
bank. Previously written bits are read in their post-Hadamard basis.
Terminal ports are used in their writer's bank only.
-/

@[expose] public section
namespace DepthReduction.Pairing.RoundWriteKernel
open Bank Junction Slots TerminalWrites JointWrites

variable {A : Type} [DecidableEq A]
abbrev Basis := Wire → Bool
abbrev Stages := List JunctionBank
abbrev Clock (bs : Stages) := Fin bs.length

def privateTime : Wire → Option ℕ
  | .write s .. => some (s.bank/2)
  | _ => none

def terminalTime : Wire → Option ℕ
  | .terminal s .. => some (s.bank/2+1)
  | _ => none

def TargetScope (k : ℕ) (b : JunctionBank) :=
  (∀ w ∈ Fourier.targetNames b.rows, privateTime w = some k) ∧
  (∀ z ∈ b.outputs, terminalTime z.2 = some k) ∧
  Function.Injective (port b.outputs) ∧
  (∀ t ∈ b.bank, ∀ w ∈ t, terminalTime w ≠ none → w ∈ b.outputs.map Prod.snd)

private theorem earlier_outputs (j : ℕ) (outer inner : A → Bool) (l r : Poly A) (prev : Frames A) :
    ∀ z ∈ (adjacent j outer inner l r prev).outputs, terminalTime z.2 = some (j+1) := by
  intro z hz
  rw [adjacent,block_outputs] at hz
  rcases List.mem_append.mp hz with h|h
  · obtain ⟨s,hs,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    simp only [terminalTime,numbered_block j l (by omega) s hs]
  · obtain ⟨s,hs,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    simp only [terminalTime,numbered_block j r (by omega) s hs]

private theorem weaken {p : Poly Wire} {P Q : Wire → Prop} (h : From P p) (sub : ∀ w, P w → Q w) :
    From Q p := fun t ht => ⟨(h t ht).1,fun w hw => sub w ((h t ht).2 w hw)⟩

private theorem scope (j : ℕ) (prev : Block A) (valid : Valid j prev) (outer inner : A → Bool)
    (ls rs : List (OldSite A)) (same : ∀ s ∈ ls++rs, s.id.bank/2 = j)
    (old : ∀ z ∈ prev.outputs, terminalTime z.2 = some j) :
    TargetScope j ⟨(makeBlock outer inner ls rs prev.outgoing).rows,prev.outputs⟩ := by
  let rows := (makeBlock outer inner ls rs prev.outgoing).rows
  let P (w : Wire) := terminalTime w ≠ none → w ∈ prev.outputs.map Prod.snd
  have ordinary (w : Wire) (h : nonterminal w) : P w := by cases w <;> simp_all [P,nonterminal,terminalTime]
  have fixed (w : Wire) (h : Fourier.fixed w) : P w := by cases w <;> simp_all [P,Fourier.fixed,terminalTime]
  have target (w) (hw : w ∈ Fourier.targetNames rows) : privateTime w = some j := by
    obtain ⟨s,hs,i,d,rfl⟩ := Fourier.target_origin outer inner ls rs prev.outgoing hw
    simp [privateTime,same s hs]
  refine ⟨target,old,valid.distinct,?_⟩
  have combined : From P (Junction.compile rows ++ writes prev.outputs) := by
    apply from_add
    · apply from_rows
      intro r hr
      obtain ⟨nat,graph⟩ := Fourier.row_fixed outer inner ls rs prev.outgoing r hr
      apply from_mul (from_add (from_lit (fixed _ nat)) _) (from_add (weaken graph fixed) _)
      · apply from_rows; intro f hf
        simp only [rows,makeBlock,assembleBlock,List.mem_append] at hr
        rcases hr with (h|h)|h
        · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
          obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hf
          obtain ⟨k,_,rfl⟩ := List.mem_map.mp hm
          exact weaken (valid.native z hz k) ordinary
        · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
          contradiction
        · obtain ⟨s,_,h⟩ := List.mem_flatMap.mp h
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
          contradiction
      · apply from_rows; intro w hw
        have h := target w (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,hr,hw⟩))
        exact from_lit (by cases w <;> simp_all [P,privateTime,terminalTime])
    · apply from_rows; intro z hz
      exact from_mul (weaken (valid.ports z hz).1 ordinary) (from_lit (fun _ => List.mem_map.mpr ⟨_,hz,rfl⟩))
  exact fun t ht w hw => (combined t ht).2 w hw

private theorem indexed (cut : ℕ → A → Bool) (j : ℕ) (prev : Block A) (ps : List (Poly A))
    (valid : Valid j prev) (old : ∀ z ∈ prev.outputs, terminalTime z.2 = some j) :
    ∀ i b, (layout cut (2*j) prev ps)[i]? = some b → TargetScope (j+i) b := by
  have empty (k : ℕ) (p : Block A) (h : Valid k p) (ht : ∀ z ∈ p.outputs, terminalTime z.2 = some k) :
      TargetScope k ⟨[],p.outputs⟩ := scope k p h (fun _ => false) (fun _ => false) [] [] (by simp) ht
  have full (l r : Poly A) (k : ℕ) (p : Block A) (h : Valid k p) (ht : ∀ z ∈ p.outputs, terminalTime z.2 = some k) :
      TargetScope k ⟨(adjacent k (cut (2*k)) (cut (2*k+1)) l r p.outgoing).rows,p.outputs⟩ :=
    scope k p h _ _ _ _ (fun s hs => (List.mem_append.mp hs).elim
      (numbered_block k l (by omega) s) (numbered_block k r (by omega) s)) ht
  induction ps using List.twoStepInduction generalizing j prev with
  | nil =>
    rintro (_|i) b eq
    · obtain rfl := Option.some.inj eq
      exact empty _ _ valid old
    · simp [layout] at eq
  | singleton l =>
    rintro (_|(_|i)) b eq
    · obtain rfl := Option.some.inj eq
      exact full l [] _ _ valid old
    · obtain rfl := Option.some.inj eq
      exact empty _ _ (adjacent_valid j _ _ l [] _) (earlier_outputs j _ _ l [] _)
    · simp [layout] at eq
  | cons_cons l r tail ih =>
    rintro (_|i) b eq
    · obtain rfl := Option.some.inj eq
      exact full l r _ _ valid old
    · let next := adjacent j (cut (2*j)) (cut (2*j+1)) l r prev.outgoing
      have e : (layout cut (2*(j+1)) next tail)[i]? = some b := by simpa [next,adjacent,layout,Nat.mul_add] using eq
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih (j+1) next (adjacent_valid ..) (earlier_outputs j (cut (2*j)) (cut (2*j+1)) l r prev.outgoing) i b e

def stages (cut : ℕ → A → Bool) (ps : List (Poly A)) := layout cut 0 ⟨[],[],[]⟩ ps

theorem address_scope (cut : ℕ → A → Bool) (ps : List (Poly A)) (i : Clock (stages cut ps)) :
    TargetScope i.val ((stages cut ps).get i) := by
  simpa only [Nat.zero_add,List.get_eq_getElem] using indexed cut 0 _ ps empty_valid (by simp) i.val _ (List.getElem?_eq_getElem i.isLt)

abbrev Terminal (b : JunctionBank) := Fin b.outputs.length
abbrev Private (b : JunctionBank) := Fourier.Target b.rows
abbrev Variables (bs : Stages) := (i : Clock bs) × (Terminal (bs.get i) ⊕ Private (bs.get i))
abbrev Choices (b : JunctionBank) := (Terminal b → Bool) × (Private b → Bool)

def name (bs : Stages) (a : Variables bs) : Wire :=
  a.2.elim (port (bs.get a.1).outputs) Subtype.val

theorem terminal_port (bs : Stages) (h : ∀ i : Clock bs, TargetScope i (bs.get i))
    (i : Clock bs) (q : Terminal (bs.get i)) :
    terminalTime (port (bs.get i).outputs q) = some i.val := (h i).2.1 _ (List.get_mem _ q)

theorem private_port (bs : Stages) (h : ∀ i : Clock bs, TargetScope i (bs.get i))
    (i : Clock bs) (q : Private (bs.get i)) : privateTime q.val = some i.val := (h i).1 q.val q.property

private theorem disjoint_kind (w : Wire) : privateTime w = none ∨ terminalTime w = none := by
  cases w <;> simp [privateTime,terminalTime]

private def writer (w : Wire) := (privateTime w).or (terminalTime w)

private theorem name_clock (bs : Stages) (h : ∀ i : Clock bs, TargetScope i (bs.get i)) (a : Variables bs) :
    writer (name bs a) = some a.1.val := by
  obtain ⟨i,p|q⟩ := a
  · have t := terminal_port bs h i p
    have off := (disjoint_kind _).resolve_right (t ▸ Option.some_ne_none i.val)
    change ((privateTime (port (bs.get i).outputs p)).or (terminalTime (port (bs.get i).outputs p))) = some i.val
    rw [off,t]; rfl
  · simp [writer,name,private_port bs h i q]

theorem names_injective (bs : Stages) (h : ∀ i : Clock bs, TargetScope i (bs.get i)) :
    Function.Injective (name bs) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ eq
  have idx := (name_clock bs h ⟨i,p⟩).symm.trans ((congrArg writer eq).trans (name_clock bs h ⟨j,q⟩))
  obtain rfl : i = j := Fin.ext (Option.some.inj idx)
  apply congrArg (Sigma.mk i)
  cases p with
  | inl p =>
    cases q with
    | inl q => exact congrArg Sum.inl ((h i).2.2.1 eq)
    | inr q =>
      change port _ p = q.val at eq
      have t := terminal_port bs h i p; rw [eq] at t
      exact ((disjoint_kind q.val).elim (fun bad => ((Option.some_ne_none _) ((private_port bs h i q).symm.trans bad)).elim)
        (fun bad => ((Option.some_ne_none _) (t.symm.trans bad)).elim))
  | inr p =>
    cases q with
    | inr q => exact congrArg Sum.inr (Subtype.ext eq)
    | inl q =>
      change p.val = port _ q at eq
      have t := terminal_port bs h i q; rw [←eq] at t
      exact ((disjoint_kind p.val).elim (fun bad => ((Option.some_ne_none _) ((private_port bs h i p).symm.trans bad)).elim)
        (fun bad => ((Option.some_ne_none _) (t.symm.trans bad)).elim))

/-- A single pre-cut physical assignment for every private and terminal
wire. The values are indexed by their owning emitted bank. -/
noncomputable def input (bs : Stages) (choices : (i : Clock bs) → Choices (bs.get i)) (base : Basis) : Basis :=
  Function.extend (name bs) (fun ⟨i,k⟩ => k.elim (choices i).1 (choices i).2) base

/-- At clock k the first k boundary layers have been applied. Each changing
wire was allocated to a single boundary. Native and terminal coordinates
keep their incoming computational bit. -/
def mixed (k : ℕ) (x y : Basis) (w : Wire) :=
  let boundary := (owner w).bank / 2 + 1
  if nextCut boundary w && decide (boundary ≤ k) then y w else x w

private theorem input_scope (bs : Stages) (choices : (i : Clock bs) → Choices (bs.get i)) (base : Basis) (w : Wire)
    (off : ∀ i : Clock bs, w ∉ Fourier.targetNames (bs.get i).rows ∧ w ∉ (bs.get i).outputs.map Prod.snd) :
    input bs choices base w = base w := by
  apply Function.extend_apply'
  rintro ⟨⟨i,k|q⟩,eq⟩
  · exact (off i).2 (eq ▸ List.mem_map.mpr ⟨_,(bs.get i).outputs.get_mem k,rfl⟩)
  · exact (off i).1 (eq ▸ q.property)

private theorem untouched_port (bs : Stages) (k : Clock bs) (sc : ∀ i : Clock bs, TargetScope i (bs.get i)) (w : Wire)
    (v : Basis) (t : Terminal (bs.get k) → Bool) (off : terminalTime w = none) :
    onPorts (bs.get k).outputs v t w = v w := by
  apply Function.extend_apply'
  rintro ⟨p,eq⟩
  have hit := terminal_port bs sc k p; rw [eq,off] at hit; contradiction

private theorem bank_value (bs : Stages) (sc : ∀ i : Clock bs, TargetScope i (bs.get i))
    (locality : CutLocal (bs.map JunctionBank.bank) nextCut) (k : Clock bs)
    (base out : Basis) (choices : (i : Clock bs) → Choices (bs.get i)) :
    let b := bs.get k
    eval b.bank (mixed k.val (input bs choices base) out) =
      eval b.bank (Fourier.vary b.rows (onPorts b.outputs (mixed k.val base out) (choices k).1) (choices k).2) := by
  intro b
  have get (a : Variables bs) : input bs choices base (name bs a) =
      a.2.elim (choices a.1).1 (choices a.1).2 := (names_injective bs sc).extend_apply ..
  apply TerminalWrites.eval_eq
  intro m hm w hw
  by_cases privateAt : w ∈ Fourier.targetNames b.rows
  · let q : Private b := ⟨w,privateAt⟩
    have atq := private_port bs sc k q
    have before : mixed k.val (input bs choices base) out w = input bs choices base w := by
      cases w <;> simp_all [privateTime,mixed,owner,nextCut,q]
    exact before.trans ((get ⟨k,.inr q⟩).trans (by simp [q,Fourier.vary,privateAt]))
  rw [Fourier.vary,dite_eq_right privateAt]
  by_cases terminalAt : terminalTime w ≠ none
  · have hit := (sc k).2.2.2 m hm w hw terminalAt
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp hit
    obtain ⟨i,rfl⟩ := List.get_of_mem hz
    change port b.outputs i = w at eq
    have atp := terminal_port bs sc k i
    rw [eq] at atp
    have before : mixed k.val (input bs choices base) out w = input bs choices base w := by
      cases w <;> simp_all [terminalTime,mixed,nextCut]
    rw [before,←eq,onPorts,(sc k).2.2.1.extend_apply]
    exact get ⟨k,.inl i⟩
  have noTerminal := not_not.mp terminalAt
  rw [untouched_port bs k sc _ _ _ noTerminal]
  by_cases prior : nextCut ((owner w).bank/2+1) w && decide ((owner w).bank/2+1 ≤ k.val)
  · simp only [mixed,prior,ite_true]
  have notHit (i : Clock bs) : w ∉ Fourier.targetNames (bs.get i).rows ∧ w ∉ (bs.get i).outputs.map Prod.snd := by
    constructor
    · intro hit
      have tag := (sc i).1 w hit
      have cutAt : nextCut (i.val+1) w = true := by cases w <;> simp_all [privateTime,nextCut]
      have index : (bs.map JunctionBank.bank)[k.val]? = some b.bank := by simp [b,k.isLt]
      have pos := locality _ _ index m hm w hw (i.val+1) cutAt
      have time : (owner w).bank/2 = i.val := by cases w <;> simp_all [privateTime,owner]
      rw [time] at prior
      have unequal : i.val+1 ≠ k.val := by
        intro h; exact prior (Bool.and_eq_true_iff.mpr ⟨cutAt,decide_eq_true h.le⟩)
      have eq : i = k := Fin.ext (by omega)
      subst i; exact privateAt hit
    · intro hit; obtain ⟨z,hz,eq⟩ := List.mem_map.mp hit
      have tag := (sc i).2.1 z hz
      rw [eq,noTerminal] at tag; contradiction
  simp only [mixed,input_scope bs choices base w notHit]

def Supported (b : JunctionBank) (v out : Basis) :=
  (∀ r ∈ b.rows, ∀ w ∈ r.targets, out w = eval r.label v) ∧
  (∀ z ∈ b.outputs, out z.2 = eval z.1.expand v)

noncomputable def writeWeight (b : JunctionBank) (out : Basis) (a : Choices b) :=
  TerminalWrites.Fourier b.outputs a.1 (out ∘ port b.outputs) *
    Junction.Fourier.kernel (out ∘ Subtype.val) a.2

def ReadsOnly (b : JunctionBank) (w : Wire) : Prop :=
  w ∉ Fourier.targetNames b.rows ∧ w ∉ b.outputs.map Prod.snd

/-- The simultaneous writes use disjoint targets. Neither labels nor graph
endpoints depend on any target written by this bank. -/
structure WriteSeparated (b : JunctionBank) : Prop where
  rowReads : ∀ r ∈ b.rows, From (ReadsOnly b) r.label ∧ From (ReadsOnly b) r.graphPhase
  frameReads : ∀ z ∈ b.outputs, From (ReadsOnly b) z.1.expand
  terminalUnique : Function.Injective (port b.outputs)
  targetDisjoint : ∀ z ∈ b.outputs, z.2 ∉ Fourier.targetNames b.rows

private theorem ports_preserve (b : JunctionBank) (v : Basis) (u : Terminal b → Bool)
    {w : Wire} (off : w ∉ b.outputs.map Prod.snd) : onPorts b.outputs v u w = v w := by
  apply Function.extend_apply'
  rintro ⟨i,eq⟩
  exact off (List.mem_map.mpr ⟨_, b.outputs.get_mem i, eq⟩)

/-- Derive the local Fourier contraction solely from the separation of the
actual reads and writes. The graph polynomial can vary with the backend. -/
theorem correct_of_separated (b : JunctionBank) (h : WriteSeparated b) : b.Correct := by
  classical
  intro v out final
  let addr : Fourier.Target b.rows ↪ Wire := Function.Embedding.subtype _
  let moved (u : Terminal b → Bool) (t : Private b → Bool) := Fourier.vary b.rows (onPorts b.outputs v u) t
  have unchanged (u : Terminal b → Bool) (t : Private b → Bool) (w : Wire) (hw : ReadsOnly b w) :
      moved u t w = v w := by
    simp only [moved, Fourier.vary, dite_eq_right hw.1, ports_preserve b v u hw.2]
  have fresh (u : Terminal b → Bool) : Junction.Fourier.Independent b.rows v (moved u) := by
    intro r hr t
    exact ⟨Fourier.eval_fixed (h.rowReads r hr).1 v _ (unchanged u t),
      Fourier.eval_fixed (h.rowReads r hr).2 v _ (unchanged u t)⟩
  have privateWrite (u : Terminal b → Bool) := Junction.Fourier.compiled_write addr b.rows v (moved u)
    (fun t a => by simp [moved,Fourier.vary,addr,a.property])
    (fun r hr w hw => ⟨⟨w,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,hr,hw⟩)⟩,rfl⟩) (fresh u) out
  have writeRead : From (fun w => w ∉ Fourier.targetNames b.rows) (writes b.outputs) := by
    apply from_rows
    intro z hz
    exact from_mul (weaken (h.frameReads z hz) (fun _ hw => hw.1)) (from_lit (h.targetDisjoint z hz))
  have writesUnchanged (u : Terminal b → Bool) (t : Private b → Bool) :
      eval (writes b.outputs) (moved u t) = eval (writes b.outputs) (onPorts b.outputs v u) :=
    Fourier.eval_fixed writeRead _ _ (fun _ off => by simp [moved,Fourier.vary,off])
  have sign (a c : Bool) : phase (xor a c) = phase a * phase c := by
    cases a <;> cases c <;> norm_num [phase]
  have contraction (u : Terminal b → Bool) :
      (∑ t : Private b → Bool, Junction.Fourier.kernel out t * phase (eval b.bank (moved u t))) =
      if out = Junction.Fourier.labels addr b.rows v then
        phase (Junction.Fourier.graph b.rows v) * phase (eval (writes b.outputs) (onPorts b.outputs v u)) else 0 := by
    simp only [JunctionBank.bank,eval_add,sign,writesUnchanged,← mul_assoc,← Finset.sum_mul,privateWrite]
    split <;> simp
  have terminalFresh : TerminalWrites.Fresh b.outputs := by
    intro z hz m hm w hw q hq eq
    exact ((h.frameReads z hz m hm).2 w hw).2 (List.mem_map.mpr ⟨q,hq,eq⟩)
  change (∑ u, ∑ t : Private b → Bool, TerminalWrites.Fourier b.outputs u final *
    (Junction.Fourier.kernel out t * phase (eval b.bank (moved u t)))) =
      if out = Junction.Fourier.labels addr b.rows v ∧ final = label b.outputs v then
        phase (Junction.Fourier.graph b.rows v) else 0
  simp only [← Finset.mul_sum,contraction]
  by_cases ok : out = Junction.Fourier.labels addr b.rows v
  · have endWrite := write_exact b.outputs v final h.terminalUnique terminalFresh
    simp only [ok,true_and,ite_true]
    simp_rw [mul_left_comm (TerminalWrites.Fourier b.outputs _ final)]
    rw [← Finset.mul_sum,endWrite]
    split <;> simp
  · simp [ok]

open scoped Classical in
/-- Normalized write contraction at a fixed transcript, for one junction. -/
def Observed (b : JunctionBank) : Prop :=
  ∀ (v out : Basis),
  (∑ u : Terminal b → Bool, ∑ t : Private b → Bool,
    TerminalWrites.Fourier b.outputs u (out ∘ port b.outputs) *
      (Junction.Fourier.kernel (out ∘ Subtype.val) t *
        phase (eval b.bank (Fourier.vary b.rows (onPorts b.outputs v u) t)))) =
    if Supported b v out then phase (Junction.Fourier.graph b.rows v) else 0

theorem observed_of_correct (b : JunctionBank) (h : b.Correct) (uniq : (b.rows.flatMap Row.targets).Nodup) :
    Observed b := by
  intro v out
  let addr : Fourier.Target b.rows ↪ Wire := Function.Embedding.subtype _
  have value (r) (hr : r ∈ b.rows) (w : Fourier.Target b.rows) (hw : w.val ∈ r.targets) :=
    Fourier.value_of_owned b.rows v r hr w hw uniq
  have privateOK : out ∘ Subtype.val = Junction.Fourier.labels addr b.rows v ↔
      ∀ r ∈ b.rows, ∀ w ∈ r.targets, out w = eval r.label v := by
    constructor
    · intro agree r hr w hw
      let a : Fourier.Target b.rows := ⟨w,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,hr,hw⟩)⟩
      exact (congrFun agree a).trans (value r hr a hw)
    · intro agree; funext w
      obtain ⟨r,hr,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp w.property)
      exact (agree r hr w hw).trans (value r hr w hw).symm
  rw [h v (out ∘ Subtype.val) (out ∘ port b.outputs)]
  have support := and_congr privateOK (supported_iff b.outputs v out)
  by_cases ok : Supported b v out
  · rw [ite_eq_left ok, ite_eq_left (support.mpr ok)]
  · rw [ite_eq_right ok, ite_eq_right (fun h => ok (support.mp h))]

open scoped Classical in
/-- Address scope and a bank-local Fourier contraction suffice for the
chronological contraction of any emitted pairing chain. -/
theorem contracted_of_stages (bs : Stages)
    (scope : ∀ i : Clock bs, TargetScope i (bs.get i))
    (locality : CutLocal (bs.map JunctionBank.bank) nextCut)
    (correct : ∀ b ∈ bs, Observed b) (base out : Basis) :
    (∑ a : (i : Clock bs) → Choices (bs.get i),
      ∏ i : Clock bs, writeWeight (bs.get i) out (a i) *
        phase (eval (bs.get i).bank (mixed i.val (input bs a base) out))) =
      if ∀ i : Clock bs, Supported (bs.get i) (mixed i.val base out) out then
        ∏ i : Clock bs, phase (Junction.Fourier.graph (bs.get i).rows (mixed i.val base out)) else 0 := by
  classical
  let block (i : Clock bs) (p : Choices (bs.get i)) :=
    let b := bs.get i
    writeWeight b out p * phase (eval b.bank
      (Fourier.vary b.rows (onPorts b.outputs (mixed i.val base out) p.1) p.2))
  have joint (a : (i : Clock bs) → Choices (bs.get i)) (i : Clock bs) :
      writeWeight (bs.get i) out (a i) * phase (eval (bs.get i).bank (mixed i.val (input bs a base) out)) =
        block i (a i) := by
    dsimp only [block]
    rw [bank_value bs scope locality]
  have one (i : Clock bs) :
      (∑ p, block i p) = if Supported (bs.get i) (mixed i.val base out) out then
          phase (Junction.Fourier.graph (bs.get i).rows (mixed i.val base out)) else 0 := by
    have localEq := correct (bs.get i) (bs.get_mem i) (mixed i.val base out) out
    change (∑ p : (_ × _), block i p) = _
    rw [Fintype.sum_prod_type]
    simpa only [block,writeWeight,mul_assoc] using localEq
  simp only [joint,← Fintype.prod_sum block,one,Finset.prod_ite_zero,Finset.mem_univ,true_implies]

open scoped Classical in
/-- Contract the private and terminal input variables of the paper pairing
chain at a fixed output transcript and fixed remaining input bits. -/
theorem contracted (cut : ℕ → A → Bool) (ps : List (Poly A)) (base out : Basis) :
    let bs := stages cut ps
    (∑ a : (i : Clock bs) → Choices (bs.get i),
      ∏ i : Clock bs, writeWeight (bs.get i) out (a i) *
        phase (eval (bs.get i).bank (mixed i.val (input bs a base) out))) =
      if ∀ i : Clock bs, Supported (bs.get i) (mixed i.val base out) out then
        ∏ i : Clock bs, phase (Junction.Fourier.graph (bs.get i).rows (mixed i.val base out)) else 0 := by
  apply contracted_of_stages _ (address_scope cut ps) _ _ base out
  · rw [show (stages cut ps).map JunctionBank.bank = rewrite cut ps from (rewrite_writes cut ps).1]
    exact rewrite_local cut ps
  · intro b hb v out
    have eq := observed cut ps b hb v out
    by_cases ok : Supported b v out
    · rw [ite_eq_left ok]
      unfold Supported at ok
      simpa only [ite_eq_left ok] using eq
    · rw [ite_eq_right ok]
      unfold Supported at ok
      simpa only [ite_eq_right ok] using eq

open Circuit Circuit.CutKernel Circuit.TerminalChain

abbrev active (bs : Stages) : ActiveChain := ⟨Wire,bs.map JunctionBank.bank,nextCut⟩

def before (bs : Stages) (k : ℕ) : Finset (active bs).Register :=
  Finset.univ.filter fun w => nextCut ((owner w.val).bank/2+1) w.val && decide ((owner w.val).bank/2+1 ≤ k)

private theorem before_zero (bs : Stages) : before bs 0 = ∅ := by
  ext w; simp [before]

private theorem before_succ (bs : Stages) (k : ℕ) :
    before bs (k+1) = before bs k ∪ (active bs).cutSet (k+1) := by
  ext w
  simp only [before,ActiveChain.cutSet,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
    Bool.and_eq_true,decide_eq_true_eq]
  obtain ⟨w,hw⟩ := w
  cases w <;> simp [nextCut,owner] <;> omega

private theorem walk (bs : Stages) (x y : Basis) (qs : List {p // p ∈ (active bs).banks}) (k : ℕ) :
    entry (before bs k) (x ∘ Subtype.val) (y ∘ Subtype.val) ((active bs).ticks k qs) =
      ((qs.zipIdx k).map (fun z => phase (eval z.1.val (mixed z.2 x y)))).prod *
        entries (before bs (k+qs.length)) (x ∘ Subtype.val) (y ∘ Subtype.val) := by
  induction qs generalizing k with
  | nil => simp [ActiveChain.ticks,entry]
  | cons p qs ih =>
    have atBasis : mix (before bs k) (x ∘ Subtype.val) (y ∘ Subtype.val) = mixed k x y ∘ Subtype.val := by
      funext w; simp [mixed,mix,before]
    change phase (eval ((active bs).restrictBank p) _) *
      entry (before bs k ∪ (active bs).cutSet (k+1)) _ _ ((active bs).ticks (k+1) qs) = _
    rw [atBasis,(active bs).restrict_eval p (mixed k x y),←before_succ,ih]
    simp [Nat.add_comm,Nat.add_left_comm,mul_assoc]

/-- The diagonal product under the global Fourier sum is precisely the
phase of the native active-chain matrix element. All undressed boundary
Hadamard entries and fixed-wire deltas are displayed as the final factor. -/
theorem scheduled_matrix_of_stages (bs : Stages) (x y : Basis) :
    let c := active bs
    execute c.steps (NativeBank.basis (x ∘ Subtype.val)) (y ∘ Subtype.val) =
      (∏ i : Clock bs, phase (eval (bs.get i).bank (mixed i.val x y))) *
        entries (before bs bs.length) (x ∘ Subtype.val) (y ∘ Subtype.val) := by
  intro c
  rw [c.steps_entry (fun _ _ _ => nextCut_unique),←before_zero bs,walk]
  have time : 0 + c.banks.attach.length = bs.length := by simp [c,active]
  rw [time]; congr 1
  rw [← List.prod_ofFn]
  apply congrArg List.prod
  apply List.ext_getElem
  · simp [c,active]
  · intro k h₁ h₂; simp [c,active]

theorem scheduled_matrix (cut : ℕ → A → Bool) (ps : List (Poly A)) (x y : Basis) :
    let bs := stages cut ps
    let c := active bs
    execute c.steps (NativeBank.basis (x ∘ Subtype.val)) (y ∘ Subtype.val) =
      (∏ i : Clock bs, phase (eval (bs.get i).bank (mixed i.val x y))) *
        entries (before bs bs.length) (x ∘ Subtype.val) (y ∘ Subtype.val) :=
  scheduled_matrix_of_stages (stages cut ps) x y

open Paper.Composition

/-- Matrix column for the actual full native schedule, including the
spectator Hadamards on names omitted from the active monomial list. The
rightmost factor is their independent amplitude at the chosen output. -/
theorem physical_matrix (s : RoundState) (x y : Basis) (η : Ket s.advance.spectators.Wire)
    (z : s.advance.spectators.Wire → Bool) :
    let bs := stages s.chain.cut s.chain.banks
    let input := relabel s.layout (tensor (NativeBank.basis (x ∘ Subtype.val)) η)
    let output := (Sum.elim (y ∘ Subtype.val) z) ∘ s.layout.symm
    execute s.scheduledSteps input output =
      ((∏ i : Clock bs, phase (eval (bs.get i).bank (mixed i.val x y))) *
        entries (before bs bs.length) (x ∘ Subtype.val) (y ∘ Subtype.val)) *
        run (HiddenCuts.ticks s.hiddenCut 1 s.advance.chain.steps.length) η z := by
  intro bs state dest
  have middle : execute s.advance.chain.steps (NativeBank.basis (x ∘ Subtype.val)) (y ∘ Subtype.val) =
      (∏ i : Clock bs, phase (eval (bs.get i).bank (mixed i.val x y))) *
        entries (before bs bs.length) (x ∘ Subtype.val) (y ∘ Subtype.val) := by
    let F (polys : List (Poly Wire)) :=
      let c : ActiveChain := ⟨Wire,polys,nextCut⟩
      execute c.steps (NativeBank.basis (x ∘ Subtype.val)) (y ∘ Subtype.val)
    have eq := congrArg F (rewrite_writes s.chain.cut s.chain.banks).1
    exact eq.symm.trans (scheduled_matrix s.chain.cut s.chain.banks x y)
  change execute ((HiddenCuts.scheduled _ _ 1 s.advance.chain.steps).map (renameStep s.layout))
    (relabel s.layout (tensor (NativeBank.basis (x ∘ Subtype.val)) η)) dest = _
  rw [rename_execute,HiddenCuts.scheduled_product]
  have back : dest ∘ s.layout = Sum.elim (y ∘ Subtype.val) z := by
    funext i
    change Sum.elim (y ∘ Subtype.val) z (s.layout.symm (s.layout i)) = _
    rw [Equiv.symm_apply_apply]
  simp only [relabel,back,tensor]
  exact congrArg (fun v => v * run (HiddenCuts.ticks s.hiddenCut 1 s.advance.chain.steps.length) η z) middle

end DepthReduction.Pairing.RoundWriteKernel

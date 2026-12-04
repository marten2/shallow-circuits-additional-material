module

public import DepthReduction.PairingBranch
public import DepthReduction.FrameReceiver
public import DepthReduction.ExtractionSequence

/-! # Terminal records of a paper pairing round

The terminal Fourier sign writes all corrected Pauli records into distinct
qubits. These are the ports queried by the ordered exterior interactions.
-/
@[expose] public section

namespace DepthReduction.Pairing.TerminalWrites
open Bank Junction SiteCompiler Slots Branch

abbrev Outputs := List (FrameTerm Wire × Wire)

def port (xs : Outputs) (i : Fin xs.length) := (xs.get i).2
def label (xs : Outputs) (v : Wire → Bool) (i : Fin xs.length) := eval (xs.get i).1.expand v
noncomputable def onPorts (xs : Outputs) (v : Wire → Bool) (t : Fin xs.length → Bool) :=
  Function.extend (port xs) t v

theorem eval_eq (p : Poly α) (x y : α → Bool) (h : ∀ t ∈ p, ∀ a ∈ t, x a = y a) :
    eval p x = eval p y := by
  induction p with
  | nil => rfl
  | cons t ps ih =>
    have eq := List.map_inj_left.mpr (h t (by simp))
    have ht : t.all x = t.all y := by simpa [List.all_map] using congrArg (List.all · id) eq
    change xor _ _ = xor _ _
    rw [ht]; exact congrArg (xor (t.all y)) (ih (fun u hu => h _ (by simp [hu])))

def Fresh (xs : Outputs) := ∀ z ∈ xs, ∀ t ∈ z.1.expand, ∀ w ∈ t, ∀ q ∈ xs, q.2 ≠ w

private theorem eval_onPorts {xs : Outputs} (h : Fresh xs) (v : Wire → Bool) (t : Fin xs.length → Bool) (i : Fin xs.length) :
    eval (xs.get i).1.expand (onPorts xs v t) = label xs v i := by
  apply eval_eq; intro u hu w hw
  apply Function.extend_apply'
  rintro ⟨j,hj⟩
  exact h _ (xs.get_mem i) u hu w hw _ (xs.get_mem j) hj

private theorem phase_par (xs : List Bool) : phase (Junction.parity xs) = (xs.map phase).prod := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change phase (xor b (Junction.parity xs)) = phase b * (xs.map phase).prod
    rw [← ih]; cases b <;> cases Junction.parity xs <;> norm_num [phase]

theorem write_phase (xs : Outputs) (v : Wire → Bool) (t : Fin xs.length → Bool)
    (nd : Function.Injective (port xs)) (fresh : Fresh xs) :
    phase (eval (writes xs) (onPorts xs v t)) = ∏ i, phase (label xs v i && t i) := by
  unfold writes
  rw [Junction.eval_sum,phase_par]
  simp only [List.map_map,Function.comp_def,← List.prod_ofFn,List.ofFn_eq_map]
  let f (z : FrameTerm Wire × Wire) := phase (eval (mul z.1.expand (lit z.2)) (onPorts xs v t))
  change (xs.map f).prod = _
  rw [← congrArg (List.map f) (List.map_get_finRange xs),List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  change phase (eval (mul (xs.get i).1.expand (lit (port xs i))) (onPorts xs v t)) = _
  rw [eval_mul,eval_lit,eval_onPorts fresh]
  change phase (_ && Function.extend _ t v (port xs i)) = _
  rw [nd.extend_apply]

noncomputable def Fourier (xs : Outputs) (t out : Fin xs.length → Bool) : ℂ :=
  ∏ i, scale * scale * phase (out i && t i)

/-- The normalized Fourier slice on the target bundle has no residual phase
and vanishes at every incorrect joint output. -/
theorem write_exact (xs : Outputs) (v : Wire → Bool) (out : Fin xs.length → Bool)
    (nd : Function.Injective (port xs)) (fresh : Fresh xs) :
    (∑ t, Fourier xs t out * phase (eval (writes xs) (onPorts xs v t))) =
      if out = label xs v then 1 else 0 := by
  simp only [write_phase xs v _ nd fresh,Fourier,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i t => (scale*scale*phase (out i && t)) * phase (label xs v i && t))]
  have bit (o b : Bool) : (∑ t : Bool, (scale*scale*phase (o && t))*phase (b && t)) =
      if o = b then 1 else 0 := by
    cases o <;> cases b <;> norm_num [Fintype.sum_bool,phase,scale_sq]
  simp only [bit,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const_one]
  exact if_congr ⟨funext,fun eq i => congrFun eq i⟩ rfl rfl

def nonterminal : Wire → Prop
  | .terminal .. => False
  | _ => True

private theorem left_fresh (s : OldSite α) (i : Fin s.axes.length) : From nonterminal ((left s none).frame i).expand := by
  exact from_left (left s none) i nonterminal trivial trivial (fun _ => trivial) (fun _ _ => trivial)

theorem right_fresh [DecidableEq α] (cut : α → Bool) (ls : List (OldSite α)) (s : OldSite α) (i : Fin s.axes.length) :
    From nonterminal (((right cut ls s).frame i).expand) := by
  let R := right cut ls s
  have route (sub : List (Fin s.axes.length)) (j : ℕ) (k : Fin (R.terms sub).length) (b : Bool) :
      From nonterminal ((R.route sub j k).compile b) := by
    apply route_from cut ls s sub j k b
    · intro w hw
      obtain ⟨p,_,ht⟩ := List.mem_flatMap.mp (List.get_mem (R.terms sub) k)
      rcases inherited_origin cut ls s p _ ht with hn|⟨_,_,orig⟩
      · rw [hn] at hw; obtain rfl := List.mem_singleton.mp hw; trivial
      · have hh := orig w hw; cases w <;> simp_all [AtReceiver,nonterminal]
    · intros; trivial
    · intros; trivial
  have err sub b j : From nonterminal (R.errorAt sub b j) := by
    intro t ht
    obtain ⟨q,hq,ht⟩ := List.mem_flatten.mp ht
    obtain ⟨⟨u,_⟩,_,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
    exact route sub u p b t ht
  have shifted sub b e o : From nonterminal (R.shifted sub b e o) := from_add (from_add (from_lit trivial) (err sub b e)) (err sub b o)
  apply from_add (from_add (from_lit trivial) (from_lit trivial))
  apply from_rows; intro sub _
  unfold Right.singlet quadratic
  rw [List.map_map]
  apply from_rows
  rintro ⟨e,o⟩ _
  exact from_mul (shifted sub true e o) (shifted sub false e o)

def addresses (s : OldSite α) := (List.finRange s.axes.length).map (fun (i : Fin s.axes.length) => Wire.terminal s.id i)

def recordList (ss : List (OldSite α)) (f : (s : OldSite α) → Fin s.axes.length → FrameTerm Wire) : Outputs :=
  ss.flatMap fun s => (List.finRange s.axes.length).map fun i => (f s i,Wire.terminal s.id i)

theorem record_ports (ss : List (OldSite α)) (f : (s : OldSite α) → Fin s.axes.length → FrameTerm Wire) :
    (recordList ss f).map Prod.snd = ss.flatMap addresses := by
  simp only [recordList,List.map_flatMap,List.map_map,Function.comp_def]; rfl

theorem block_outputs [DecidableEq α] (outer inner : α → Bool) (ls rs : List (OldSite α)) (prev : Frames α) :
    (makeBlock outer inner ls rs prev).outputs =
      recordList ls (fun s => (left s none).frame) ++ recordList rs (fun s => (right inner ls s).frame) := by
  simp [makeBlock,assembleBlock,recordList,List.flatMap_map]

def IsOutput (z : FrameTerm Wire × Wire) : Prop := From nonterminal z.1.expand ∧ ∃ id i, z.2 = .terminal id i

private theorem record_support (ss : List (OldSite α)) (f : (s : OldSite α) → Fin s.axes.length → FrameTerm Wire)
    (fresh : ∀ s i, From nonterminal (f s i).expand) :
    ∀ z ∈ recordList ss f, IsOutput z := by
  intro z hz
  obtain ⟨s,_,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  exact ⟨fresh _ _,_,_,rfl⟩

theorem block_support [DecidableEq α] (outer inner : α → Bool) (ls rs : List (OldSite α)) (prev : Frames α)
    (z) (hz : z ∈ (makeBlock outer inner ls rs prev).outputs) : IsOutput z := by
  rw [block_outputs] at hz
  rcases List.mem_append.mp hz with h|h
  · exact record_support _ _ left_fresh _ h
  · exact record_support _ _ (right_fresh inner ls) _ h

theorem block_fresh [DecidableEq α] (outer inner : α → Bool) (ls rs : List (OldSite α)) (prev : Frames α) :
    Fresh (makeBlock outer inner ls rs prev).outputs := by
  have support := block_support outer inner ls rs prev
  intro z hz t ht w hw u hu eq
  obtain ⟨id,i,e⟩ := (support _ hu).2
  obtain rfl := eq
  have h := ((support _ hz).1 _ ht).2 _ hw
  rw [e] at h; exact h

theorem addresses_unique (ss : List (OldSite α)) (nd : (ss.map OldSite.id).Nodup) :
    (ss.flatMap addresses).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro s _
    exact List.Nodup.map (fun i j h => Fin.ext (Wire.terminal.inj h).2) (List.nodup_finRange _)
  · apply (List.pairwise_map.mp nd).imp
    intro a b ne
    apply List.disjoint_iff_ne.mpr
    rintro u hu v hv eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    exact ne (Wire.terminal.inj eq).1

theorem numbered_ids (l r : Poly α) (j : ℕ) :
    ((number j l ++ number (j+1) r).map OldSite.id).Nodup := by
  rw [List.map_append,List.nodup_append']
  refine ⟨number_unique ..,number_unique ..,?_⟩
  apply List.disjoint_iff_ne.mpr
  rintro _ ha _ hb eq
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
  obtain ⟨i,rfl⟩ := numbered_site _ _ hs
  obtain ⟨k,rfl⟩ := numbered_site _ _ hu
  have bad : j = j+1 := congrArg SiteId.bank eq
  omega

theorem numbered_injective [DecidableEq α] (outer inner : α → Bool) (l r : Poly α) (j : ℕ) (prev : Frames α) :
    Function.Injective (port (makeBlock outer inner (number j l) (number (j+1) r) prev).outputs) := by
  let xs := (makeBlock outer inner (number j l) (number (j+1) r) prev).outputs
  have nd : (xs.map Prod.snd).Nodup := by
    simp only [xs,block_outputs,List.map_append,record_ports,← List.flatMap_append]
    exact addresses_unique _ (numbered_ids l r j)
  intro i k eq
  have bound : (xs.map Prod.snd).length = xs.length := List.length_map _
  have inj := List.nodup_iff_injective_get.mp nd
  have h : Fin.cast bound.symm i = Fin.cast bound.symm k := inj (by simpa [port,xs,List.get_eq_getElem] using eq)
  exact Fin.ext (congrArg (@Fin.val (xs.map Prod.snd).length) h)

/-- Fourier transform of the actual terminal sign for a numbered paired
block, including padding by the empty bank. -/
theorem block_write [DecidableEq α] (outer inner : α → Bool) (l r : Poly α) (j : ℕ) (prev : Frames α)
    (v out : Wire → Bool) :
    let xs := (makeBlock outer inner (number j l) (number (j+1) r) prev).outputs
    (∑ t, Fourier xs t (out ∘ port xs) * phase (eval (writes xs) (onPorts xs v t))) =
      if out ∘ port xs = label xs v then 1 else 0 :=
  write_exact _ _ _ (numbered_injective outer inner l r j prev) (block_fresh outer inner _ _ prev)

theorem supported_iff (xs : Outputs) (v out : Wire → Bool) :
    out ∘ port xs = label xs v ↔ ∀ z ∈ xs, out z.2 = eval z.1.expand v := by
  constructor
  · intro h z hz
    obtain ⟨i,rfl⟩ := List.get_of_mem hz
    exact congrFun h i
  · intro h
    exact funext fun i => h _ (xs.get_mem i)

private theorem record_iff (ss : List (OldSite α)) (f : (s : OldSite α) → Fin s.axes.length → FrameTerm Wire)
    (v out : Wire → Bool) :
    (∀ z ∈ recordList ss f, out z.2 = eval z.1.expand v) ↔
      ∀ s ∈ ss, ∀ i : Fin s.axes.length, out (.terminal s.id i) = eval (f s i).expand v := by
  constructor
  · intro h s hs i
    exact h _ (List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨i,by simp,rfl⟩⟩)
  · intro h z hz
    obtain ⟨s,hs,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact h s hs i

theorem supported_block [DecidableEq α] (outer inner : α → Bool) (ls rs : List (OldSite α)) (prev : Frames α)
    (v out : Wire → Bool) :
    let xs := (makeBlock outer inner ls rs prev).outputs
    out ∘ port xs = label xs v ↔
      (∀ s ∈ ls, ∀ i : Fin s.axes.length, out (.terminal s.id i) = eval ((left s none).corrected i) v) ∧
      (∀ s ∈ rs, ∀ i : Fin s.axes.length, out (.terminal s.id i) = eval ((right inner ls s).corrected i) v) := by
  dsimp only
  rw [supported_iff,block_outputs,List.forall_mem_append,record_iff,record_iff]
  rfl

/-- All frames written at the outgoing junctions, enumerated in exactly the
order in which the source sites are extracted. -/
def outputBlocks [DecidableEq α] (cut : ℕ → α → Bool) (j : ℕ) : List (Poly α) → List Outputs
  | [] => []
  | [l] => [recordList (number j l) (fun s => (left s none).frame)]
  | l::r::rest =>
    let ls := number j l
    let rs := number (j+1) r
    (recordList ls (fun s => (left s none).frame) ++ recordList rs (fun s => (right (cut (j+1)) ls s).frame))
      :: outputBlocks cut (j+2) rest

/-- In the first bank the previous block supplied the frame writes; later
banks write the preceding block's frames, with a final write-only bank. -/
def junctionRows [DecidableEq α] (cut : ℕ → α → Bool) (j : ℕ) (prev : Block α) :
    List (Poly α) → List (Poly Wire)
  | [] => [[]]
  | [l] => [Junction.compile (makeBlock (cut j) (cut (j+1)) (number j l) [] prev.outgoing).rows,[]]
  | l::r::rest =>
    let block := makeBlock (cut j) (cut (j+1)) (number j l) (number (j+1) r) prev.outgoing
    Junction.compile block.rows :: junctionRows cut (j+2) block rest

theorem actual_writes [DecidableEq α] (cut : ℕ → α → Bool) (j : ℕ) (prev : Block α) (ps : List (Poly α)) :
    emit cut j prev ps = List.zipWith (· ++ ·) (junctionRows cut j prev ps)
      ((prev.outputs :: outputBlocks cut j ps).map writes) := by
  induction ps using List.twoStepInduction generalizing j prev with
  | nil => rfl
  | singleton l => simp [emit,junctionRows,outputBlocks,block_outputs,recordList]
  | cons_cons l r rest ih => simp [emit,junctionRows,outputBlocks,ih,block_outputs]

open Circuit.ExtractionClifford

private theorem target_ports (ls : List (OldSite (Fin n))) (basis : Fin n → Bool) :
    (((ls.map (fun s => (⟨s,basis⟩ : Item n))).flatMap Item.targets).map Axis.port) = ls.flatMap addresses := by
  simp only [List.map_flatMap,List.flatMap_map,Function.comp_def,Item.targets,List.map_map]
  rfl

/-- The ordered exterior circuit queries precisely the targets written by
the emitted banks, including repeated old literal occurrences. -/
theorem extractor_ports (ps : List (Poly (Fin n))) (cut : ℕ → Fin n → Bool) (j : ℕ) (basis : Fin n → Bool) :
    ((outputBlocks cut j ps).flatten.map Prod.snd) =
      (((enumerate j basis cut ps).flatMap Item.targets).map Axis.port) := by
  induction ps using List.twoStepInduction generalizing j basis with
  | nil => rfl
  | singleton l => simp [outputBlocks,enumerate,record_ports,target_ports]
  | cons_cons l r rest ih =>
    simp only [outputBlocks,List.flatten_cons,List.map_append,record_ports,enumerate,List.flatMap_append,target_ports]
    simp only [List.append_assoc]
    congr 1; congr 1
    exact ih _ _

/-- A supported terminal transcript at every physical write bank reads
every old axis with the local frame value specified at its own address. -/
theorem all_supported [DecidableEq α] (ps : List (Poly α)) (cut : ℕ → α → Bool) (j : ℕ) (v out : Wire → Bool) :
    (∀ xs ∈ outputBlocks cut j ps, out ∘ port xs = label xs v) ↔
      ∀ z ∈ (outputBlocks cut j ps).flatten, out z.2 = eval z.1.expand v := by
  simp only [supported_iff,List.mem_flatten]
  constructor
  · rintro h z ⟨xs,hs,hz⟩; exact h xs hs z hz
  · intro h xs hs z hz; exact h z ⟨xs,hs,hz⟩

/-- Read a corrected frame directly from its generating polynomial at its
terminal address. Other wires have the default value false. -/
noncomputable def decoded (xs : Outputs) (v : Wire → Bool) (w : Wire) : Bool := by
  classical
  exact if h : ∃ z ∈ xs, z.2 = w then eval h.choose.1.expand v else false

private theorem decode_mem (xs : Outputs) (v out : Wire → Bool)
    (h : ∀ z ∈ xs, out z.2 = eval z.1.expand v) (w : Wire) (hw : w ∈ xs.map Prod.snd) :
    out w = decoded xs v w := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
  have here : ∃ u ∈ xs, u.2 = z.2 := ⟨z,hz,rfl⟩
  rw [decoded,dite_eq_left here,←h _ here.choose_spec.1,here.choose_spec.2]

private theorem word_agrees (us : List (Axis (Fin n) Wire)) (a b : Wire → Bool)
    (agree : ∀ u ∈ us, a u.port = b u.port) (ψ : Circuit.Ket (Fin n)) :
    word us a ψ = word us b ψ := by
  induction us generalizing ψ with
  | nil => rfl
  | cons u us ih =>
    have same := agree u (List.mem_cons_self ..)
    have hu : u.action a ψ = u.action b ψ := by unfold Axis.action; rw [same]
    change word us a (u.action a ψ) = word us b (u.action b ψ)
    rw [hu]; exact ih (fun s hs => agree _ (by simp [hs])) _

/-- On every supported branch the complete ordered exterior Pauli frame is
controlled by the generated frame polynomials evaluated on the raw transcript. -/
theorem supported_word (ps : List (Poly (Fin n))) (cut : ℕ → Fin n → Bool) (j : ℕ) (basis : Fin n → Bool)
    (v out : Wire → Bool) (supported : ∀ xs ∈ outputBlocks cut j ps, out ∘ port xs = label xs v)
    (ψ : Circuit.Ket (Fin n)) :
    let axes := (enumerate j basis cut ps).flatMap Item.targets
    word axes out ψ = word axes (decoded (outputBlocks cut j ps).flatten v) ψ := by
  dsimp only
  apply word_agrees
  intro u hu
  apply decode_mem _ _ _ ((all_supported ps cut j v out).mp supported)
  rw [extractor_ports ps cut j basis]
  exact List.mem_map.mpr ⟨u,hu,rfl⟩

/-- For an actual terminal Fourier output the native extractor's entire
ordered branch equals the old signs followed by the decoded frame. -/
theorem supported_contract (ps : List (Poly (Fin n))) (cut : ℕ → Fin n → Bool) (j : ℕ) (basis : Fin n → Bool)
    (v out : Wire → Bool) (supported : ∀ xs ∈ outputBlocks cut j ps, out ∘ port xs = label xs v)
    (ψ : Circuit.Ket (Fin n)) :
    let us := enumerate j basis cut ps
    contract out [] us ψ = Slots.scale^(arityCount us) •
      word (us.flatMap Item.targets) (decoded (outputBlocks cut j ps).flatten v) (signs us ψ) := by
  dsimp only
  calc
    _ = _ := contract_exact (enumerate j basis cut ps) [] out ψ
    _ = _ := by rw [List.nil_append,supported_word ps cut j basis v out supported]

end DepthReduction.Pairing.TerminalWrites

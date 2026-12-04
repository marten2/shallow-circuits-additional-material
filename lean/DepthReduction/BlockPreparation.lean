module

public import DepthReduction.FrameIncidence
public import DepthReduction.PairingShear
public import DepthReduction.PreparationGraph
public import DepthReduction.NativeSlots
public import DepthReduction.SignedCube

/-! # Default phases and internal switches on the same physical block

Default-edge endpoints which occur in the shear are routed to its existing
physical wires. Only the remaining endpoints extend the block register.
-/

@[expose] public section

namespace DepthReduction.Pairing.Preparation
open Bank Circuit Junction Shear

variable (ss : List Switch) (es : PreparationGraph.Edges Wire) (ambient : Finset Wire)

def extraNames := (PreparationGraph.names es ∪ ambient) \ (earlyNames ss ∪ lateNames ss)
abbrev Extra := ↥(extraNames ss es ambient)
abbrev ReadWire := Late ss ⊕ Extra ss es ambient
abbrev Raw := ReadWire ss es ambient ⊕ Early ss

def name : Raw ss es ambient → Wire := Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val

def place (w : PreparationGraph.Register es) : Raw ss es ambient :=
  if e : w.val ∈ earlyNames ss then .inr ⟨w,e⟩ else
  if l : w.val ∈ lateNames ss then .inl (.inl ⟨w,l⟩) else
    .inl (.inr ⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ w.property,by simp [e,l]⟩⟩)

@[simp] theorem name_place (w : PreparationGraph.Register es) :
    name ss es ambient (place ss es ambient w) = w := by
  unfold place
  split
  · rfl
  · split <;> rfl

def first (i : Fin es.length) := place ss es ambient (PreparationGraph.first es i)
def second (i : Fin es.length) := place ss es ambient (PreparationGraph.second es i)

noncomputable def liftedRows (e : Early ss) : Poly (ReadWire ss es ambient) :=
  (rows ss e).map (List.map Sum.inl)

private theorem renamed_eval {A B : Type*} (p : Poly A) (x : A ⊕ B → Bool) :
    eval (p.map (List.map Sum.inl)) x = eval p (x ∘ Sum.inl) := by
  induction p with
  | nil => rfl
  | cons t p ih => simp only [List.map_cons,eval,List.foldr_cons,List.all_map] at *; rw [ih]

theorem row_degree (e : Early ss) : degreeLE (liftedRows ss es ambient e) 2 := by
  rintro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  simpa only [List.length_map] using (Flatten.Block.rows_quadratic
    (table (V := Empty) ss (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0)) (edges ss) e r hr)

abbrev Scratch := NativeBank.Work (CoherentWrite.polynomial (liftedRows ss es ambient) CoherentWrite.controls)

noncomputable def program : Program (Raw ss es ambient ⊕ (Fin es.length ⊕ Scratch ss es ambient)) :=
  onSharedData (GraphPhase.compile (first ss es ambient) (second ss es ambient)) (CoherentWrite.compile (liftedRows ss es ambient))

noncomputable def moved (x : Raw ss es ambient → Bool) : Raw ss es ambient → Bool :=
  Sum.elim (x ∘ Sum.inl) (fun e => xor (x (.inr e))
    (eval (rows ss e) (fun l => x (.inl (.inl l)))))

theorem exact_action (ψ : Ket (Raw ss es ambient)) :
    run (program ss es ambient) (cleanInput ψ) =
      cleanInput (fun x => GraphPhase.phase (first ss es ambient) (second ss es ambient) (moved ss es ambient x) * ψ (moved ss es ambient x)) := by
  rw [program,onSharedData_exact _ _ _ _ (GraphPhase.exact_action (first ss es ambient) (second ss es ambient)) (CoherentWrite.write_exact (liftedRows ss es ambient))]
  apply congrArg cleanInput
  funext x
  have eq : CoherentWrite.move (CoherentWrite.values (liftedRows ss es ambient)) CoherentWrite.controls x =
      moved ss es ambient x := by
    funext q
    cases q with
    | inl l => rfl
    | inr e => simp [CoherentWrite.move,CoherentWrite.values,CoherentWrite.controls,moved,liftedRows,renamed_eval,Function.comp_def]
  rw [eq]

def depthBound := 18

theorem depth_bound : depth (program ss es ambient) ≤ depthBound := by
  rw [program,onSharedData_depth,(GraphPhase.resources ..).2.1]
  exact Nat.add_le_add_left (CoherentWrite.depth_quadratic _ (row_degree ss es ambient)) 5

theorem width_bound :
    Fintype.card (Raw ss es ambient ⊕ (Fin es.length ⊕ Scratch ss es ambient)) ≤
      ambient.card + 3*es.length + ss.length + 9*(ss.map fun sw => sw.difference.length).sum := by
  have hextra : Fintype.card (Extra ss es ambient) ≤ 2*es.length+ambient.card := by
    rw [Fintype.card_coe]
    apply (Finset.card_le_card (Finset.sdiff_subset : extraNames ss es ambient ⊆ PreparationGraph.names es ∪ ambient)).trans
    apply (Finset.card_union_le ..).trans
    apply Nat.add_le_add_right
    apply (List.toFinset_card_le _).trans
    exact (Bank.flatten_bound es (fun e => [e.1,e.2]) 2 (by simp)).trans_eq (Nat.mul_comm ..)
  have work := (CoherentWrite.resources (liftedRows ss es ambient) 2 (row_degree ss es ambient)).2
  have count := site_count ss
  rw [edge_count] at count
  simp only [liftedRows,List.length_map] at work
  have data := data_width ss
  change Fintype.card (((Late ss ⊕ Extra ss es ambient) ⊕ Early ss) ⊕ (Fin es.length ⊕ Scratch ss es ambient)) ≤ _
  simp only [Fintype.card_sum,Fintype.card_fin]
  change Fintype.card (Late ss) + Fintype.card (Extra ss es ambient) + Fintype.card (Early ss) +
    (es.length + Fintype.card (NativeBank.Work _)) ≤ _
  omega

private theorem prod_sign (bs : List Bool) : (bs.map Slots.phase).prod = Slots.phase (parity bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons,List.prod_cons,ih]; change _ = Slots.phase (xor b (parity bs))
                    cases b <;> cases parity bs <;> norm_num [Slots.phase]

theorem graph_value (v : Wire → Bool) :
    GraphPhase.phase (first ss es ambient) (second ss es ambient) (v ∘ name ss es ambient) = Slots.phase (PreparationGraph.bit es v) := by
  rw [GraphPhase.phase,← List.prod_ofFn,List.ofFn_eq_map]
  have h := PreparationGraph.exponent_restrict es v
  rw [← h,PreparationGraph.exponent,← prod_sign]
  simp [first,second,List.map_map,Function.comp_def,Bool.and_comm]

private theorem bit_edges (qs : PreparationGraph.Edges Wire) (v : Wire → Bool) :
    Flatten.Block.bit (PreparationGraph.bit qs v) = Flatten.Block.edgeSum qs (Flatten.Block.bit ∘ v) := by
  have add (a b : Bool) : Flatten.Block.bit (xor a b) = Flatten.Block.bit a + Flatten.Block.bit b := by decide +revert
  have mul (a b : Bool) : Flatten.Block.bit (a && b) = Flatten.Block.bit a * Flatten.Block.bit b := by decide +revert
  induction qs with
  | nil => rfl
  | cons e qs ih =>
    change Flatten.Block.bit (xor (v e.1 && v e.2) (PreparationGraph.bit qs v)) = _ + _
    rw [add,mul,ih]; rfl

/-- The native write reads precisely the selected named matching differences.
Multiple physical destinations selecting the same early bit contribute to one row. -/
theorem selected_value (e : Early ss) (v : Wire → Bool) :
    eval (rows ss e) (v ∘ Subtype.val) =
      PreparationGraph.bit (selected ss (fun w => decide (tap w = some e.val))) v := by
  let t := table (V := Empty) ss (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0)
  have h := t.rows_value (edges ss) (fun _ _ => rfl) e (v ∘ Subtype.val)
  change Flatten.Block.bit (eval (rows ss e) (v ∘ Subtype.val)) =
    t.phi ((Flatten.Block.bit ∘ v) ∘ Subtype.val) e at h
  have phys := phi_selected (V := Empty) ss (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) e (Flatten.Block.bit ∘ v)
  have inject : Function.Injective Flatten.Block.bit := by decide
  exact inject (h.trans (phys.trans (bit_edges _ v).symm))

/-- Parity of the designated Fourier slots and the quadratic shear are the two
summands of each early endpoint in an emitted left matching. -/
theorem early_endpoint (s : OldSite α) (dest : List (Option SiteId)) (sub : List ℕ) (j : ℕ)
    (v : Wire → Bool) :
    eval (earlyEndpoint s ss dest sub j).expand v =
      xor (parity (dest.map (fun d => v (.early s.id sub j d))))
        (PreparationGraph.bit (selected ss fun w => decide (tap w = some (.early s.id sub j none))) v) := by
  have lookup (w : Wire) : (match w with
    | .early id ss h _ => id == s.id && ss == sub && h == j
    | _ => false) = decide (tap w = some (.early s.id sub j none)) := by
    apply Bool.eq_iff_iff.mpr
    cases w <;> simp [tap,and_assoc]
  simp [Endpoint.expand,earlyEndpoint,eval_add,quadratic,eval_sum,eval_mul,eval_lit,
    List.map_map,Function.comp_def,PreparationGraph.bit]
  apply congrArg (fun test => parity ((selected ss test).map (fun e => v e.1 && v e.2)))
  exact funext lookup

/-- Assigned slot wires for the real receivers followed by the local readout
on the original live wire. -/
def slotAddress : (ds : List SiteId) → NativeSlots.Wire ds.length → Option SiteId
  | [], _ => none
  | s::_, .inl _ => some s
  | _::ds, .inr j => slotAddress ds j

theorem slot_parity (ds : List SiteId) (v : Option SiteId → Bool) :
    eval (NativeSlots.parityBank ds.length) (v ∘ slotAddress ds) =
      parity ((none::ds.map some).map v) := by
  rw [NativeSlots.parityBank_eval]
  induction ds with
  | nil => change v none = xor (v none) false; simp
  | cons s ds ih =>
    change xor (v (some s)) (Slots.parity ds.length (NativeSlots.bits ds.length (v ∘ slotAddress ds))) = _
    rw [ih]
    change xor (v (some s)) (xor (v none) _) = xor (v none) (xor (v (some s)) _)
    exact Bool.xor_left_comm ..

/-- In a generated block, the emitted early matching polynomial uses exactly
the physical parity consumed by the native slot encoding and the same edge
list as the prepared shear. -/
theorem generated_endpoint_for [DecidableEq α] (cut : α → Bool) (rs : List (OldSite α)) (st : List Switch)
    (s : OldSite α) (sub : List ℕ) (j : ℕ) (v : Wire → Bool) :
    let receivers := (rs.filter fun r => r.axes.any fun a => cut a && s.axes.contains a).map OldSite.id
    let bitAt := fun dst => v (.early s.id sub j dst)
    eval (earlyEndpoint s st (destinations cut s rs) sub j).expand v =
      xor (eval (NativeSlots.parityBank receivers.length) (bitAt ∘ slotAddress receivers))
        (PreparationGraph.bit (selected st fun w => decide (tap w = some (.early s.id sub j none))) v) := by
  dsimp only
  rw [early_endpoint,slot_parity]
  simp only [destinations,List.map_map,Function.comp_def]

theorem generated_endpoint [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α))
    (s : OldSite α) (sub : List ℕ) (j : ℕ) (v : Wire → Bool) :
    let st := blockSwitches cut ls rs
    let receivers := (rs.filter fun r => r.axes.any fun a => cut a && s.axes.contains a).map OldSite.id
    let bitAt := fun dst => v (.early s.id sub j dst)
    eval (earlyEndpoint s st (destinations cut s rs) sub j).expand v =
      xor (eval (NativeSlots.parityBank receivers.length) (bitAt ∘ slotAddress receivers))
        (PreparationGraph.bit (selected st fun w => decide (tap w = some (.early s.id sub j none))) v) :=
  generated_endpoint_for cut rs (blockSwitches cut ls rs) s sub j v

def slotReceivers [DecidableEq α] (cut : α → Bool) (s : OldSite α) (rs : List (OldSite α)) :=
  (rs.filter fun r => r.axes.any fun a => cut a && s.axes.contains a).map OldSite.id

def measuredEndpoint (st : List Switch) (id : SiteId) (ds : List SiteId) (sub : List ℕ)
    (j : ℕ) (v : Wire → Bool) :=
  xor (eval (NativeSlots.parityBank ds.length) (fun i => v (.early id sub j (slotAddress ds i))))
    (PreparationGraph.bit (selected st fun w => decide (tap w = some (.early id sub j none))) v)

private theorem parity_cat (xs ys : List Bool) : parity (xs ++ ys) = xor (parity xs) (parity ys) := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih => simpa [parity,Bool.xor_assoc] using congrArg (xor x) ih

private theorem parity_groups (qs : List β) (f : β → List Bool) :
    parity (qs.flatMap f) = parity (qs.map fun q => parity (f q)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [List.flatMap_cons,parity_cat,ih,List.map_cons]; rfl

private theorem literal_eval (w : Wire) (v : Wire → Bool) : eval (literal w).expand v = v w := by
  simp [literal,Endpoint.expand,eval_add,eval_sum,eval_lit,quadratic,parity]

/-- Every multiplicative term of the left matching phase is evaluated at its
native slot parity shifted by the generated shear. Direct switches contribute
their graph phase once under the corresponding write selector. -/
theorem left_graph_for [DecidableEq α] (cut : α → Bool) (rs : List (OldSite α)) (st : List Switch) (s : OldSite α)
    (i : Fin s.axes.length) (fs : List (FrameTerm Wire)) (v : Wire → Bool) :
    let ds := slotReceivers cut s rs
    let subs := (SiteCompiler.subsets s.axes.length).filter (·.contains i)
    let n := 2^s.axes.length
    let directSelector := fun w => match w with
      | .write id j _ => id == s.id && j == i.val
      | _ => false
    eval (leftRow s (destinations cut s rs) st i fs).graphPhase v =
      xor (parity (subs.map fun sub =>
        let odd := sub.length%2 == 1
        PreparationGraph.bit (SiteCompiler.matching n odd false ++ SiteCompiler.matching n odd true)
          (fun j => measuredEndpoint st s.id ds (sub.map Fin.val) j v)))
        (PreparationGraph.bit (selected st directSelector) v) := by
  dsimp only
  have full (sub : List ℕ) (j : ℕ) := generated_endpoint_for cut rs st s sub j v
  simp only [Row.graphPhase,leftRow,leftPhase,earlyPairs,direct,quadratic,eval_sum,
    List.map_append,List.map_flatMap,List.map_map,Function.comp_def,eval_mul,parity_cat,
    parity_groups,literal_eval,full,PreparationGraph.bit,measuredEndpoint,slotReceivers]
  rfl

theorem left_graph [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) (s : OldSite α)
    (i : Fin s.axes.length) (fs : List (FrameTerm Wire)) (v : Wire → Bool) :
    let st := blockSwitches cut ls rs
    let ds := slotReceivers cut s rs
    let subs := (SiteCompiler.subsets s.axes.length).filter (·.contains i)
    let n := 2^s.axes.length
    let directSelector := fun w => match w with
      | .write id j _ => id == s.id && j == i.val
      | _ => false
    eval (leftRow s (destinations cut s rs) st i fs).graphPhase v =
      xor (parity (subs.map fun sub =>
        let odd := sub.length%2 == 1
        PreparationGraph.bit (SiteCompiler.matching n odd false ++ SiteCompiler.matching n odd true)
          (fun j => measuredEndpoint st s.id ds (sub.map Fin.val) j v)))
        (PreparationGraph.bit (selected st directSelector) v) :=
  left_graph_for cut rs (blockSwitches cut ls rs) s i fs v

theorem moved_early (e : Early ss) (v : Wire → Bool) :
    moved ss es ambient (v ∘ name ss es ambient) (.inr e) =
      xor (v e.val) (PreparationGraph.bit (selected ss (fun w => decide (tap w = some e.val))) v) := by
  exact congrArg (xor (v e.val)) (selected_value ss e v)

def exitNames (s : OldSite α) := (List.finRange s.axes.length).map (fun i => Wire.dataExit s.id i none)

def localNames (s : OldSite α) := exitNames s ++ (SiteCompiler.subsets s.axes.length).flatMap fun sub =>
  (List.range (2^s.axes.length)).map fun j => Wire.early s.id (sub.map Fin.val) j none

def routeExits (r : ProbeProgram.Route Wire) :=
  [false,true].flatMap fun rail => (List.range (r.program.length+1)).map (r.exits rail)

def probeRecords [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :=
  (rs.flatMap fun r => routes (right cut ls r)).flatMap routeExits

/-- Include internal readouts even at sites with no switched edges. The
canonical local copy is the live qubit of the destination encoder. -/
def readouts [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :=
  (ls.flatMap localNames ++ rs.flatMap exitNames ++ probeRecords cut ls rs).toFinset

/-- Both preparations use the graph and stations emitted for the same pair
of old banks. -/
noncomputable def paper [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :=
  program (blockSwitches cut ls rs) (defaultEdges cut ls rs) (readouts cut ls rs)

section Slots

variable {A B T : Type} [Fintype A] [Fintype B] [Fintype T]
variable [DecidableEq A] [DecidableEq B] [DecidableEq T]

/-- All Fourier encoders are simultaneous, including source bits with no
additional destinations. The two H gates on an isolated bit cancel. -/
noncomputable def slotProgram (src : B → A) : Program (A ⊕ B) :=
  parallel [SignedCube.uniformLayer] ([] : Program B) ++
    [Scatter.layer (some ∘ src)] ++ [SignedCube.uniformLayer]

noncomputable def encoded (src : B → A) (ψ : Ket A) : Ket (A ⊕ B) :=
  run [SignedCube.uniformLayer] (fun x =>
    if ∀ j, x (.inr j) = x (.inl (src j)) then run [SignedCube.uniformLayer] ψ (x ∘ Sum.inl) else 0)

theorem slotProgram_exact (src : B → A) (ψ : Ket A) :
    run (slotProgram src) (cleanInput ψ) = encoded src ψ := by
  simp only [slotProgram,run_append,logical_action]
  apply congrArg (run [SignedCube.uniformLayer])
  funext x
  rw [run_singleton,Scatter.layer_act]
  change (if ∀ j, Scatter.copyWord (some ∘ src) x (.inr j) = false then _ else 0) = _
  simp [Scatter.copyWord,Function.comp_def]

def exchange : ((A ⊕ T) ⊕ B) ≃ ((A ⊕ B) ⊕ T) where
  toFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
  invFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)
  left_inv := by rintro ((a|t)|b) <;> rfl
  right_inv := by rintro ((a|b)|t) <;> rfl

omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq T] in
private theorem exchange_input (ψ : Ket A) :
    relabel (exchange (B := B) (T := T)) (cleanInput (A := B) (cleanInput (A := T) ψ)) =
      cleanInput (A := T) (cleanInput (A := B) ψ) := by
  funext x
  let bzero := ∀ j : B, x (.inl (.inr j)) = false
  let tzero := ∀ j : T, x (.inr j) = false
  change (if bzero then (if tzero then _ else 0) else 0) =
    if tzero then (if bzero then _ else 0) else 0
  by_cases h : bzero <;> by_cases k : tzero <;> simp only [h,k,ite_true,ite_false]; rfl

noncomputable def withSlots (p : Program (A ⊕ T)) (src : B → A) : Program ((A ⊕ B) ⊕ T) :=
  (parallel p ([] : Program B)).map (Layer.rename exchange.toEmbedding) ++
    parallel (slotProgram src) ([] : Program T)

theorem withSlots_exact (p : Program (A ⊕ T)) (src : B → A) (U : Ket A → Ket A)
    (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (U ψ)) (ψ : Ket A) :
    run (withSlots p src) (cleanInput (A := T) (cleanInput (A := B) ψ)) =
      cleanInput (encoded src (U ψ)) := by
  rw [withSlots,run_append,← exchange_input,rename_run,logical_action,hp,exchange_input,
    logical_action,slotProgram_exact]

omit [Fintype T] in
theorem withSlots_depth (p : Program (A ⊕ T)) (src : B → A) :
    depth (withSlots p src) = depth p + 3 := by
  change ((parallel p ([] : Program B)).map _ ++ _).length = _
  rw [List.length_append,List.length_map]
  have a := parallel_depth p ([] : Program B)
  have b := parallel_depth (slotProgram src) ([] : Program T)
  have c := parallel_depth [SignedCube.uniformLayer (A := A)] ([] : Program B)
  simp only [depth,slotProgram,List.length_append,List.length_cons,List.length_nil,Nat.max_zero] at *
  omega

end Slots

/-- Additional slots for each early wire appearing in the default or shear
register, addressed by the same receiving site list as the active junction. -/
def recipients [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) (w : Wire) : List SiteId :=
  match w with
  | .early id _ _ none | .dataExit id _ none =>
    (ls.filter fun s => s.id == id).flatMap fun s => slotReceivers cut s rs
  | _ => []

abbrev PaperRaw [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :=
  Raw (blockSwitches cut ls rs) (defaultEdges cut ls rs) (readouts cut ls rs)

abbrev Port [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :=
  (q : PaperRaw cut ls rs) × Fin (recipients cut ls rs
    (name (blockSwitches cut ls rs) (defaultEdges cut ls rs) (readouts cut ls rs) q)).length

abbrev paperName [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :=
  name (blockSwitches cut ls rs) (defaultEdges cut ls rs) (readouts cut ls rs)

/-- Every declared readout has a physical raw qubit, including an untapped
data-exit wire absent from the default matching. -/
theorem has_readout [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α))
    {w : Wire} (hw : w ∈ readouts cut ls rs) : ∃ q, paperName cut ls rs q = w := by
  let ss := blockSwitches cut ls rs
  let es := defaultEdges cut ls rs
  by_cases e : w ∈ earlyNames ss
  · exact ⟨.inr ⟨w,e⟩,rfl⟩
  by_cases l : w ∈ lateNames ss
  · exact ⟨.inl (.inl ⟨w,l⟩),rfl⟩
  exact ⟨.inl (.inr ⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hw,fun h => (Finset.mem_union.mp h).elim e l⟩⟩),rfl⟩

theorem has_exit [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α))
    (s : OldSite α) (hs : s ∈ ls ∨ s ∈ rs) (i : Fin s.axes.length) :
    ∃ q, paperName cut ls rs q = .dataExit s.id i none := by
  apply has_readout
  have ex : Wire.dataExit s.id i none ∈ exitNames s := List.mem_map.mpr ⟨i,by simp,rfl⟩
  apply List.mem_toFinset.mpr
  apply List.mem_append_left
  rcases hs with h|h
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨s,h,List.mem_append_left _ ex⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,h,ex⟩)

theorem has_early [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α))
    (s : OldSite α) (hs : s ∈ ls) (sub : List (Fin s.axes.length)) (hsub : sub ∈ SiteCompiler.subsets s.axes.length)
    (j : Fin (2^s.axes.length)) : ∃ q, paperName cut ls rs q = .early s.id (sub.map Fin.val) j none := by
  apply has_readout
  exact List.mem_toFinset.mpr <| List.mem_append_left _ <| List.mem_append_left _ <| List.mem_flatMap.mpr
    ⟨s,hs,List.mem_append_right _ (List.mem_flatMap.mpr ⟨sub,hsub,List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩⟩)⟩

/-- Every possible live or dummy path has its final X-readout wire, including
paths with no accepting CZ edge. -/
theorem has_probe_exit [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) (r : OldSite α)
    (hr : r ∈ rs) (p : ProbeProgram.Route Wire) (hp : p ∈ routes (right cut ls r))
    (rail : Bool) (j : Fin (p.program.length+1)) : ∃ q, paperName cut ls rs q = p.exits rail j := by
  apply has_readout
  apply List.mem_toFinset.mpr <| List.mem_append_right _ _
  apply List.mem_flatMap.mpr
  refine ⟨p,List.mem_flatMap.mpr ⟨r,hr,hp⟩,List.mem_flatMap.mpr ⟨rail,?_,?_⟩⟩
  · cases rail <;> simp
  · exact List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩

theorem raw_injective [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :
    Function.Injective (paperName cut ls rs) := by
  let ss := blockSwitches cut ls rs
  let es := defaultEdges cut ls rs
  have le (l : Late ss) (e : Early ss) : l.val ≠ e.val := by
    intro eq
    have h := (physicalNames cut ls rs).injective (a₁ := Sum.inl l) (a₂ := Sum.inr e) eq
    cases h
  have ez (e : Early ss) (z : Extra ss es (readouts cut ls rs)) : e.val ≠ z.val := by
    intro eq
    exact (Finset.mem_sdiff.mp z.property).2 (Finset.mem_union_left _ (eq ▸ e.property))
  have lz (l : Late ss) (z : Extra ss es (readouts cut ls rs)) : l.val ≠ z.val := by
    intro eq
    exact (Finset.mem_sdiff.mp z.property).2 (Finset.mem_union_right _ (eq ▸ l.property))
  rintro ((l|z)|e) ((l'|z')|e') h
  · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext h)
  · exact (lz l z' h).elim
  · exact (le l e' h).elim
  · exact (lz l' z h.symm).elim
  · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext h)
  · exact (ez e' z h.symm).elim
  · exact (le l' e h.symm).elim
  · exact (ez e z' h).elim
  · exact congrArg Sum.inr (Subtype.ext h)

private theorem recipient_nodup [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)}
    (I : Interface cut ls rs d a) (w : Wire) : (recipients cut ls rs w).Nodup := by
  have nd (s : OldSite α) : (slotReceivers cut s rs).Nodup :=
    I.rightUnique.sublist (List.filter_sublist.map _)
  have single (id : SiteId) :
      ((ls.filter fun s => s.id == id).flatMap fun s => slotReceivers cut s rs).Nodup := by
    have size := unique_filter ls I.leftUnique id
    generalize (ls.filter fun s => s.id == id) = xs at size ⊢
    cases xs with
    | nil => simp
    | cons s xs =>
      have empty : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using size)
      simpa [empty] using nd s
  cases w <;> simp only [recipients,List.nodup_nil]
  all_goals rename_i dst; cases dst <;> first | exact single _ | exact List.nodup_nil

def toDestination (w : Wire) (j : SiteId) : Wire :=
  match w with
  | .early s sub i _ => .early s sub i (some j)
  | .dataExit s i _ => .dataExit s i (some j)
  | _ => w

def portName [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) (p : Port cut ls rs) :=
  let w := paperName cut ls rs p.1
  toDestination w ((recipients cut ls rs w).get p.2)

def destination : Wire → Option SiteId
  | .early _ _ _ dst | .dataExit _ _ dst => dst
  | _ => none

theorem port_specs [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α))
    (w : Wire) (i : Fin (recipients cut ls rs w).length) :
    let j := (recipients cut ls rs w).get i
    tap (toDestination w j) = some w ∧ destination (toDestination w j) = some j := by
  cases w <;> try exact Fin.elim0 i
  all_goals rename_i dst; cases dst <;> first | exact Fin.elim0 i | exact ⟨rfl,rfl⟩

/-- Both the canonical source bit and its receiving site can be recovered
from the emitted wire name. Repeated monomials at distinct sites retain
their separate destination ports. -/
theorem port_injective [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)}
    (I : Interface cut ls rs d a) : Function.Injective (portName cut ls rs) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  let f := paperName cut ls rs
  have hi := port_specs cut ls rs (f p) i
  have hj := port_specs cut ls rs (f q) j
  have same := hi.1.symm.trans ((congrArg tap h).trans hj.1)
  have eq := raw_injective cut ls rs (Option.some.inj same)
  cases eq
  have ids := Option.some.inj (hi.2.symm.trans ((congrArg destination h).trans hj.2))
  exact Sigma.ext rfl (heq_of_eq ((recipient_nodup I _).get_inj_iff.mp ids))

private theorem has_port [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α))
    {w : Wire} (h : ∃ q, paperName cut ls rs q = w) {dst : SiteId}
    (hdst : dst ∈ recipients cut ls rs w) :
    ∃ p, portName cut ls rs p = toDestination w dst := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨i,hi⟩ := List.get_of_mem hdst
  exact ⟨⟨q,i⟩, congrArg (toDestination _) hi⟩

theorem has_early_slot [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α))
    (s : OldSite α) (hs : s ∈ ls) (sub : List (Fin s.axes.length)) (hsub : sub ∈ SiteCompiler.subsets s.axes.length)
    (j : Fin (2^s.axes.length)) {dst : SiteId} (hdst : dst ∈ slotReceivers cut s rs) :
    ∃ p, portName cut ls rs p = .early s.id (sub.map Fin.val) j (some dst) := by
  apply has_port cut ls rs (has_early cut ls rs s hs sub hsub j) (dst := dst)
  exact List.mem_flatMap.mpr ⟨s,List.mem_filter.mpr ⟨hs,by simp⟩,hdst⟩

theorem has_exit_slot [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α))
    (s : OldSite α) (hs : s ∈ ls) (i : Fin s.axes.length)
    {dst : SiteId} (hdst : dst ∈ slotReceivers cut s rs) :
    ∃ p, portName cut ls rs p = .dataExit s.id i (some dst) := by
  apply has_port cut ls rs (has_exit cut ls rs s (Or.inl hs) i) (dst := dst)
  exact List.mem_flatMap.mpr ⟨s,List.mem_filter.mpr ⟨hs,by simp⟩,hdst⟩

private theorem default_local [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) (w : Wire)
    (h : w ∈ PreparationGraph.names (defaultEdges cut ls rs)) : destination w = none ∧ ∃ s ∈ ls++rs, owner w = s.id := by
  obtain ⟨edge,he,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
  have bell {k : ℕ} (f : List (Fin k) → ℕ → Wire) (hf : ∀ sub j, destination (f sub j) = none ∧ ∃ s ∈ ls++rs, owner (f sub j) = s.id)
      (he : edge ∈ bellEdges k f) : destination w = none ∧ ∃ s ∈ ls++rs, owner w = s.id := by
    obtain ⟨sub,_,hp⟩ := List.mem_flatMap.mp he
    obtain ⟨ij,_,rfl⟩ := List.mem_map.mp hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> exact hf ..
  rcases List.mem_append.mp he with leftEdge|rightEdge
  · obtain ⟨s,hs,hh⟩ := List.mem_flatMap.mp leftEdge
    exact bell _ (fun _ _ => ⟨rfl,s,List.mem_append_left _ hs,rfl⟩) hh
  · obtain ⟨r,hr,hh⟩ := List.mem_flatMap.mp rightEdge
    rcases List.mem_append.mp hh with main|path
    · exact bell _ (fun _ _ => ⟨rfl,r,List.mem_append_right _ hr,rfl⟩) main
    obtain ⟨path,hp,he⟩ := List.mem_flatMap.mp path
    obtain ⟨sub,_,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨ij,_,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    rcases List.mem_append.mp he with hop|exit
    · obtain ⟨⟨v,h⟩,mem,hop⟩ := List.mem_flatMap.mp hop
      obtain ⟨⟨selector,k⟩,_,eq⟩ := List.mem_map.mp mem
      cases eq
      obtain ⟨b,_,p⟩ := List.mem_flatMap.mp hop
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp p
      rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hw : w = _ ∨ w = _) with rfl|rfl <;> exact ⟨rfl,r,List.mem_append_right _ hr,rfl⟩
    · obtain rfl := List.mem_singleton.mp exit
      rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hw : w = _ ∨ w = _) with rfl|rfl <;> exact ⟨rfl,r,List.mem_append_right _ hr,rfl⟩

private theorem readout_local [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) (w : Wire) (h : w ∈ readouts cut ls rs) :
    destination w = none ∧ ∃ s ∈ ls++rs, owner w = s.id := by
  have ex (s : OldSite α) (hs : s ∈ ls++rs) (h : w ∈ exitNames s) : destination w = none ∧ ∃ s ∈ ls++rs, owner w = s.id := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact ⟨rfl,s,hs,rfl⟩
  rcases List.mem_append.mp (List.mem_toFinset.mp h) with data|path
  swap
  · obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp path
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hp
    obtain ⟨sub,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨ij,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨rail,_,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    exact ⟨rfl,r,List.mem_append_right _ hr,rfl⟩
  rcases List.mem_append.mp data with l|r
  · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp l
    rcases List.mem_append.mp h with h|h
    · exact ex s (List.mem_append_left _ hs) h
    obtain ⟨sub,_,hj⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj; exact ⟨rfl,s,List.mem_append_left _ hs,rfl⟩
  · obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp r; exact ex s (List.mem_append_right _ hs) h

theorem raw_local [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) (q : PaperRaw cut ls rs) :
    destination (paperName cut ls rs q) = none := by
  rcases q with (l|z)|e
  · have h := late_untapped cut ls rs l
    change destination l.val = none
    generalize l.val = v at h ⊢
    cases v <;> first | rfl | cases h
  · have hz := (Finset.mem_sdiff.mp z.property).1
    exact ((Finset.mem_union.mp hz).elim (default_local cut ls rs _) (readout_local cut ls rs _)).1
  · obtain ⟨sw,_,h⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp e.property)
    change destination e.val = none
    generalize sw.control = v at h
    cases v <;> simp [tap] at h
    all_goals rw [← h]; rfl

theorem name_owner [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α))
    (x : PaperRaw cut ls rs ⊕ Port cut ls rs) :
    ∃ s ∈ ls ++ rs, owner (Sum.elim (paperName cut ls rs) (portName cut ls rs) x) = s.id := by
  have raw (q : PaperRaw cut ls rs) : ∃ s ∈ ls++rs, owner (paperName cut ls rs q) = s.id := by
    rcases q with (l|z)|e
    · obtain ⟨s,hs,eq⟩ := (late_origin cut ls rs l).2
      exact ⟨s,List.mem_append_right _ hs,eq⟩
    · have hz := (Finset.mem_sdiff.mp z.property).1
      exact ((Finset.mem_union.mp hz).elim (default_local cut ls rs _) (readout_local cut ls rs _)).2
    · obtain ⟨sw,hs,he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp e.property)
      obtain ⟨r,hr,hsw⟩ := List.mem_flatMap.mp hs
      have eq : owner e.val = owner sw.control := by
        generalize sw.control = w at he ⊢
        cases w <;> simp [tap] at he
        all_goals rw [← he]; rfl
      rcases switch_edge cut ls r hsw with h|⟨s,h,hs,_⟩
      · exact ⟨r,List.mem_append_right _ hr,eq.trans h⟩
      · exact ⟨s,List.mem_append_left _ h,eq.trans hs.symm⟩
  cases x with
  | inl q => exact raw q
  | inr p =>
    obtain ⟨s,hs,eq⟩ := raw p.1
    have same (w : Wire) (j : SiteId) : owner (toDestination w j) = owner w := by cases w <;> rfl
    exact ⟨s,hs,(same _ _).trans eq⟩

/-- Every local bit and every receiving copy occupy distinct physical names. -/
theorem all_names_injective [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)}
    (I : Interface cut ls rs d a) :
    Function.Injective (Sum.elim (paperName cut ls rs) (portName cut ls rs)) := by
  have sep (q : PaperRaw cut ls rs) (p : Port cut ls rs) : paperName cut ls rs q ≠ portName cut ls rs p := by
    intro eq
    have val := port_specs cut ls rs (paperName cut ls rs p.1) p.2
    have contra := (raw_local cut ls rs q).symm.trans ((congrArg destination eq).trans val.2)
    cases contra
  rintro (q|p) (q'|p') h
  · exact congrArg Sum.inl (raw_injective cut ls rs h)
  · exact (sep q p' h).elim
  · exact (sep q' p h.symm).elim
  · exact congrArg Sum.inr (port_injective I h)

noncomputable def slottedPaper [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :=
  withSlots (paper cut ls rs) (fun b : Port cut ls rs => b.1)

def slottedDepthBound := depthBound + 3

set_option synthInstance.maxSize 2048 in
theorem slotted_depth [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) :
    depth (slottedPaper cut ls rs) ≤ slottedDepthBound := by
  rw [slottedPaper,withSlots_depth]
  exact Nat.add_le_add_right (depth_bound _ _ _) 3

set_option synthInstance.maxSize 2048 in
theorem slotted_exact [DecidableEq α] (cut : α → Bool) (ls rs : List (OldSite α)) (ψ : Ket (PaperRaw cut ls rs)) :
    let st := blockSwitches cut ls rs
    let defEdges := defaultEdges cut ls rs
    let src := fun b : Port cut ls rs => b.1
    run (slottedPaper cut ls rs) (cleanInput (cleanInput ψ)) =
      cleanInput (encoded src (fun x => GraphPhase.phase (first st defEdges (readouts cut ls rs)) (second st defEdges (readouts cut ls rs))
        (moved st defEdges (readouts cut ls rs) x) * ψ (moved st defEdges (readouts cut ls rs) x))) :=
  withSlots_exact _ _ _ (exact_action _ _ _) ψ

private theorem port_load [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)}
    (I : Interface cut ls rs d a) (w : Wire) : (recipients cut ls rs w).length ≤ a := by
  have bound (id : SiteId) :
      ((ls.filter (fun s => s.id == id)).flatMap (fun s => slotReceivers cut s rs)).length ≤ a := by
    apply (Bank.flatten_bound _ _ a ?_).trans
    · exact (Nat.mul_le_mul_right _ (unique_filter ls I.leftUnique id)).trans_eq (Nat.one_mul _)
    · intro s hs
      unfold slotReceivers
      rw [List.length_map]
      exact I.forward s (List.mem_filter.mp hs).1
  cases w <;> simp only [recipients,List.length_nil,Nat.zero_le]
  all_goals rename_i dst; cases dst <;> first | exact bound _ | exact Nat.zero_le _

set_option synthInstance.maxSize 2048 in
theorem slotted_width [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)}
    (I : Interface cut ls rs d a) :
    let st := blockSwitches cut ls rs
    let es := defaultEdges cut ls rs
    Fintype.card ((Raw st es (readouts cut ls rs) ⊕ Port cut ls rs) ⊕ (Fin es.length ⊕ Scratch st es (readouts cut ls rs))) ≤
      (readouts cut ls rs).card + 3*es.length + st.length + 9*(st.map fun sw => sw.difference.length).sum +
        Fintype.card (Raw st es (readouts cut ls rs))*a := by
  let st := blockSwitches cut ls rs
  let es := defaultEdges cut ls rs
  have copy : Fintype.card (Port cut ls rs) ≤ Fintype.card (Raw st es (readouts cut ls rs))*a := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Finset.sum_le_sum fun i _ => port_load I _).trans_eq (by simp [st,es])
  have h := width_bound st es (readouts cut ls rs)
  change Fintype.card ((Raw st es (readouts cut ls rs) ⊕ Port cut ls rs) ⊕ (Fin es.length ⊕ Scratch st es (readouts cut ls rs))) ≤ _
  rw [Fintype.card_sum,Fintype.card_sum (α := Raw st es (readouts cut ls rs)) (β := Port cut ls rs)]
  rw [Fintype.card_sum] at h
  exact (by omega : Fintype.card (Raw st es (readouts cut ls rs)) + Fintype.card (Port cut ls rs) + Fintype.card (Fin es.length ⊕ Scratch st es (readouts cut ls rs)) ≤
    (readouts cut ls rs).card+3*es.length+st.length+9*(st.map fun sw => sw.difference.length).sum + Fintype.card (Raw st es (readouts cut ls rs))*a)

open SiteCompiler ProbeProgram

def routeCount (d : ℕ) := 2^d*(2^d*(d*(1+d*leftBudget d)))

private theorem count_routes [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)}
    (I : Interface cut ls rs d a) (r : OldSite α) (hr : r ∈ rs) :
    (routes (right cut ls r)).length ≤ routeCount d*(a+1) := by
  have powLe : 2^r.axes.length ≤ 2^d := Nat.pow_le_pow_right (by decide) (I.rightArity r hr)
  unfold routes routeCount
  rw [Nat.mul_assoc, Nat.mul_assoc]
  apply (flatten_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ ((subsets_size _).trans powLe))
  intro sub hs
  apply (flatten_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ ((swaps_size ..).trans powLe))
  intro ij _
  simpa only [List.length_map,List.length_finRange] using I.terms_size r hr sub hs

private theorem count_bells (k d : ℕ) (hk : k ≤ d) (wire : List (Fin k) → ℕ → Wire) :
    (bellEdges k wire).length ≤ 2^d*2^d := by
  have powLe : 2^k ≤ 2^d := Nat.pow_le_pow_right (by decide) hk
  apply (flatten_bound _ _ _ ?_).trans (Nat.mul_le_mul_right _ ((subsets_size _).trans powLe))
  intro sub _
  simpa only [List.length_map] using (matching_size (2^k) (sub.length%2 == 1) false).trans powLe

private theorem count_default (r : Route Wire) : (routeDefault r).length ≤ 25 := by
  have h := flatten_bound r.program (fun ch => hopEdges ch.2 (r.program.length+1) false) 8 (by
    intro ch hc
    apply (flatten_bound _ _ 4 ?_).trans (show 2*4 ≤ 8 by decide)
    intro b _
    simpa only [List.length_map,List.length_range] using Nat.add_le_add_right r.small 1)
  simp only [routeDefault,List.length_append,List.length_cons,List.length_nil]
  have := r.small
  omega

private theorem count_switch_edges (r : Route Wire) :
    ((routeSwitches r).flatMap Switch.difference).length ≤ 48 := by
  simpa [selected] using route_edges r (fun _ => true)

def preparationConstant (d : ℕ) := d+2^d*2^d+3*(2^d*2^d) + 518*routeCount d

set_option synthInstance.maxSize 2048 in
/-- All three stages together have a quadratic incidence cost. This includes
the qubits carrying the resource, all Fourier copies and temporary ports. -/
theorem interface_width [DecidableEq α] {cut : α → Bool} {ls rs : List (OldSite α)}
    (I : Interface cut ls rs d a) :
    let st := blockSwitches cut ls rs
    let es := defaultEdges cut ls rs
    Fintype.card ((Raw st es (readouts cut ls rs) ⊕ Port cut ls rs) ⊕ (Fin es.length ⊕ Scratch st es (readouts cut ls rs))) ≤
      (ls.length+rs.length)*preparationConstant d*(a+1)^2 := by
  let st := blockSwitches cut ls rs
  let es := defaultEdges cut ls rs
  let pathList := rs.flatMap (fun r => routes (right cut ls r))
  let n := ls.length+rs.length
  let bells := 2^d*2^d
  have routesLe : pathList.length ≤ n*(routeCount d*(a+1)) :=
    (flatten_bound _ _ _ (count_routes I)).trans (Nat.mul_le_mul_right _ (by dsimp [n]; omega))
  have swEq : st = pathList.flatMap routeSwitches := by
    simp [st,blockSwitches,pathList,List.flatMap_assoc,routes_switches]
  have swLe : st.length ≤ pathList.length*3 := by
    rw [swEq]
    exact flatten_bound _ _ _ (fun r _ => by simpa [routeSwitches] using r.small)
  have edgesLe : (st.map fun sw => sw.difference.length).sum ≤ pathList.length*48 := by
    rw [← List.length_flatMap,swEq,List.flatMap_assoc]
    exact flatten_bound _ _ _ (fun r _ => count_switch_edges r)
  have leftB := flatten_bound ls (fun r => bellEdges r.axes.length (left r none).bell) bells
    (fun r hr => count_bells _ _ (I.leftArity r hr) _)
  have rightB := flatten_bound rs (fun r => bellEdges r.axes.length (right cut ls r).bell) bells
    (fun r hr => count_bells _ _ (I.rightArity r hr) _)
  have defaults := flatten_bound pathList routeDefault 25 (fun r _ => count_default r)
  have esLe : es.length ≤ n*bells + pathList.length*25 := by
    simp only [es,defaultEdges,List.length_append,List.length_flatMap] at leftB rightB defaults ⊢
    simp only [List.sum_map_add,n,Nat.add_mul,List.length_flatMap,pathList,List.map_flatMap] at defaults ⊢
    simp only [List.flatMap_def,List.sum_flatten,List.map_map,Function.comp_def] at defaults
    omega
  let cost := (readouts cut ls rs).card+3*es.length+st.length+9*(st.map (fun sw => sw.difference.length)).sum
  have extraLe : (readouts cut ls rs).card ≤ n*(d+bells)+pathList.length*8 := by
    have ex (s : OldSite α) (h : s.axes.length ≤ d) : (exitNames s).length ≤ d := by simpa [exitNames] using h
    have loc (s : OldSite α) (h : s.axes.length ≤ d) : (localNames s).length ≤ d+bells := by
      have p : 2^s.axes.length ≤ 2^d := Nat.pow_le_pow_right (by decide) h
      rw [localNames,List.length_append]
      apply Nat.add_le_add (ex s h)
      exact (flatten_bound _ _ (2^d) (fun sub _ => by simpa using p)).trans
        (Nat.mul_le_mul_right _ ((subsets_size _).trans p))
    apply (List.toFinset_card_le _).trans
    rw [List.length_append]
    apply Nat.add_le_add _ (flatten_bound pathList routeExits 8 (by
      intro r _
      apply flatten_bound [false,true] _ 4
      intro rail _
      simpa only [List.length_map,List.length_range] using Nat.add_le_add_right r.small 1))
    rw [List.length_append]
    exact (Nat.add_le_add (flatten_bound _ _ _ (fun s hs => loc s (I.leftArity s hs)))
      (flatten_bound _ _ _ (fun s hs => (ex s (I.rightArity s hs)).trans (Nat.le_add_right _ _)))).trans_eq
        (Nat.add_mul ..).symm
  have costLe : cost ≤ n*preparationConstant d*(a+1) := by
    have base : n*bells ≤ n*bells*(a+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have he : n*(d+bells) ≤ n*(d+bells)*(a+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h : cost ≤ n*(d+bells)+3*(n*bells)+518*pathList.length := by dsimp [cost]; omega
    apply h.trans
    calc
      _ ≤ n*(d+bells)*(a+1)+3*(n*bells*(a+1)) + 518*(n*(routeCount d*(a+1))) := by gcongr
      _ = _ := by dsimp [preparationConstant,bells]; ring
  have rawLe : Fintype.card (Raw st es (readouts cut ls rs)) ≤ cost := by
    have h := width_bound st es (readouts cut ls rs)
    rw [Fintype.card_sum] at h; exact (Nat.le_add_right _ _).trans h
  apply (slotted_width I).trans
  change cost + Fintype.card (Raw st es (readouts cut ls rs))*a ≤ _
  calc
    _ ≤ cost + cost*a := Nat.add_le_add_left (Nat.mul_le_mul_right _ rawLe) _
    _ = cost*(a+1) := by ring
    _ ≤ (n*preparationConstant d*(a+1))*(a+1) := Nat.mul_le_mul_right _ costLe
    _ = _ := by dsimp [n]; ring

end DepthReduction.Pairing.Preparation

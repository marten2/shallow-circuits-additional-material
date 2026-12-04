module

public import DepthReduction.FlagEncoding
public import DepthReduction.PaperRestoration
public import DepthReduction.FamilyPreparation
public import DepthReduction.SeedSize

/-! # Bounded-arity flagging with a reusable scratch register

Private flags allow the controlled T gates of a source layer to act on
disjoint triples. Each triple computes its AND into one reusable qubit,
applies T, and uncomputes. The restoration driver stays a spectator.
-/

@[expose] public section
namespace DepthReduction.Circuit.OrdinaryFlag
open NativeBank FlagEncoding FamilyPreparation Paper.Restoration
noncomputable section

abbrev Data (n : ℕ) := Fin n ⊕ Flags (Fin n)
abbrev Ambient (n : ℕ) := Data n ⊕ Fin n

def label (q : Fin n) : Flags (Fin n) := .inr q

theorem distinctT (l : Layer (Fin n)) : (ts l).Nodup := by
  have distinct (gs : List (Gate (Fin n))) (h : gs.Pairwise fun g k => Disjoint g.support k.support) :
      (gs.filterMap tWire).Nodup := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      have tail := ih h.of_cons
      cases g with
      | T q =>
        simp only [List.filterMap_cons,tWire,List.nodup_cons]
        refine ⟨?_,tail⟩
        intro mem
        obtain ⟨k,hk,eq⟩ := List.mem_filterMap.mp mem
        cases k <;> simp [tWire] at eq
        rename_i key
        subst q
        have self : key ∈ (Gate.T key).support := by simp [Gate.support]
        exact (Finset.disjoint_left.mp ((List.pairwise_cons.mp h).1 _ hk)) self self
      | _ => exact tail
  exact distinct _ l.disjoint

abbrev Part := Bool ⊕ Unit
abbrev dataPort : Part := .inl false
abbrev flagPort : Part := .inl true
abbrev workPort : Part := .inr ()

def place (n : ℕ) : ((_ : Fin n) × Part) ↪ Ambient n where
  toFun := fun ⟨q,i⟩ => match i with
    | .inl false => .inl (.inl q)
    | .inl true => .inl (.inr (.inr q))
    | .inr () => .inr q
  inj' := by
    rintro ⟨q,(b|⟨⟩)⟩ ⟨r,(c|⟨⟩)⟩ <;> (repeat' casesm Bool) <;> simp

def calcAND := toffoli dataPort flagPort workPort (by decide) (by decide) (by decide)
def localPhase : Program Part := serial (calcAND ++ [.T workPort] ++ calcAND)
def rot (b : Bool) : ℂ := if b then eighthRoot else 1

private theorem local_action (ψ : Ket Part) (x : Part → Bool) :
    run localPhase ψ x = rot (xor (x workPort) (x dataPort && x flagPort)) * ψ x := by
  simp only [localPhase,run_serial,sweep_append,sweep_cons,sweep_nil,calcAND,toffoli_act]
  simp only [Gate.act,toffoli_act,Function.update_self,Function.update_of_ne (show dataPort ≠ workPort by decide),
    Function.update_of_ne (show flagPort ≠ workPort by decide),Function.update_idem,Bool.xor_assoc,
    Bool.xor_self,Bool.xor_false,Function.update_eq_self]
  rfl

def phaseClock (l : Layer (Fin n)) : Program (Ambient n) :=
  FamilyPreparation.program (fun _ : Fin n => Part) (place n) (ts l) (distinctT l) (fun _ => localPhase)

def factor (l : Layer (Fin n)) (x : Ambient n → Bool) :=
  ((ts l).map fun q => rot (xor (x (.inr q)) (x (.inl (.inl q)) && x (.inl (.inr (label q)))))).prod

private theorem product_scaled (is : List I) (s : I → ℂ) (φ : I → Ket Part) :
    product (fun _ : I => Part) (fun i => s i • φ i) is =
      (is.map s).prod • product (fun _ : I => Part) φ is := by
  induction is with
  | nil => simp [product]
  | cons i is ih =>
    rw [product,product,ih]
    funext v
    simp only [List.map_cons,List.prod_cons,tensor,Pi.smul_apply,smul_eq_mul]
    change _ = (s i * (is.map s).prod) * (φ i (v ∘ Sum.inl) * product _ φ is (v ∘ Sum.inr))
    ring

private theorem phase_basis (l : Layer (Fin n)) (x : Ambient n → Bool) :
    run (phaseClock l) (basis x) = factor l x • basis x := by
  let W := fun _ : Fin n => Part
  let loc := place n
  let xs := ts l
  let nd := distinctT l
  let coeff (q : Fin n) := rot (xor (x (.inr q)) (x (.inl (.inl q)) && x (.inl (.inr (label q)))))
  let φ := fun q => basis fun p => x (loc ⟨q,p⟩)
  have local_basis (i : Fin n) : run localPhase (φ i) = coeff i • φ i := by
    funext y; rw [local_action]
    by_cases h : y = fun p => x (loc ⟨i,p⟩)
    · subst y; rfl
    · simp [φ,basis,h]
  let empty := FamilyPreparation.program W loc xs nd (fun _ => [])
  have no_clock : empty = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero
    (FamilyPreparation.program_depth W loc xs nd (fun _ => []) 0 (fun _ _ => le_rfl)))
  have orig := FamilyPreparation.program_basis W loc xs nd (fun _ => []) x
  change run empty (basis x) = _ at orig
  rw [no_clock,run_nil] at orig
  change basis x = relabel _ (tensor (product W φ xs) _) at orig
  have found := FamilyPreparation.program_basis W loc xs nd (fun _ => localPhase) x
  change run (phaseClock l) (basis x) = relabel _ (tensor (product W (fun i => run localPhase (φ i)) xs) _) at found
  rw [found]
  simp only [local_basis]
  rw [product_scaled]
  conv_rhs => rw [orig]
  funext y
  simp only [relabel,tensor,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rfl

private theorem phase_action (l : Layer (Fin n)) (ψ : Ket (Ambient n)) :
    run (phaseClock l) ψ = fun y => factor l y * ψ y := by
  classical
  have expansion : ψ = ∑ x, ψ x • basis x := by funext y; simp [basis,Finset.sum_apply,mul_ite]
  rw [← linearRun_apply]
  conv_lhs => rw [expansion,map_sum]
  funext y
  simp [Finset.sum_apply,map_smul,linearRun_apply,phase_basis,basis,mul_ite,mul_comm]

private theorem clean_phase (l : Layer (Fin n)) (ψ : Ket (Data n)) :
    run (phaseClock l) (cleanInput ψ) = cleanInput (fun v =>
      PhaseLayer.factor (fun _ => .T) (CoherentWrite.values (rows label l) v) * ψ v) := by
  funext y
  rw [phase_action]
  by_cases h : ∀ q, y (.inr q) = false
  · simp only [cleanInput,h,implies_true,ite_true]
    congr 1
    unfold PhaseLayer.factor
    rw [← List.prod_ofFn,List.ofFn_eq_map]
    have indexed := congrArg (List.map (fun q : Fin n => rot (y (.inl (.inl q)) && y (.inl (.inr (label q)))))) (List.map_get_finRange (ts l))
    simp only [factor,h,Bool.false_xor]
    rw [←indexed,List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left; intro j _
    simp [Function.comp_def,CoherentWrite.values,rows,Bank.eval,PhaseLayer.Kind.factor,
      PhaseLayer.Kind.root,rot]
  · simp [cleanInput,h]

def cliff (l : Layer (Fin n)) : Program (Data n) :=
  parallel [selected (fun _ => false) l] ([] : Program (Flags (Fin n)))

def clock (l : Layer (Fin n)) : Program (Ambient n) := parallel (cliff l) [] ++ phaseClock l

theorem clock_exact (l : Layer (Fin n)) (φ : Ket (Data n)) :
    run (clock l) (cleanInput φ) = cleanInput (clockAction label l φ) := by
  rw [clock,run_append,logical_action,clean_phase]
  rfl

def compile (p : Program (Fin n)) : Program (Ambient n) := p.flatMap clock

theorem compile_exact (p : Program (Fin n)) (φ : Ket (Data n)) :
    run (compile p) (cleanInput φ) = cleanInput (action label p φ) := by
  induction p generalizing φ with
  | nil => rfl
  | cons l p ih =>
    change run (clock l ++ compile p) _ = _
    rw [run_append,clock_exact,ih]; rfl

theorem compile_depth (p : Program (Fin n)) : depth (compile p) ≤ 76*p.length := by
  have each (l : Layer (Fin n)) : depth (clock l) ≤ 76 := by
    have h := FamilyPreparation.program_depth (fun _ : Fin n => Part) (place n) (ts l) (distinctT l)
      (fun _ => localPhase) 75 (fun _ _ => by decide)
    change (phaseClock l).length ≤ 75 at h
    change ((parallel (cliff l) []) ++ phaseClock l).length ≤ _
    rw [List.length_append]
    change 1 + _ ≤ _
    omega
  induction p with
  | nil => simp [compile,depth]
  | cons l p ih =>
    have hl := each l
    change (clock l ++ compile p).length ≤ 76*(p.length+1)
    simp only [List.length_append]; unfold depth at hl ih; omega

theorem ambient_width (n : ℕ) : Fintype.card (Ambient n) = 3*n+1 := by
  simp only [Ambient,Data,Flags,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  omega


/-- Relabel the three registers to the ordinal used by the spatial seed. -/
def number (n : ℕ) := Fintype.equivFin (Ambient n)
def program (p : Program (Fin n)) := (compile p).map (Layer.rename (number n).toEmbedding)

private def boundedGate [DecidableEq W] : Gate W → Bool
  | .fanout .. => false
  | _ => true

private def boundedLayer [DecidableEq W] (l : Layer W) := ∀ g ∈ l.gates, boundedGate g = true
private def bounded [DecidableEq W] (p : Program W) := ∀ l ∈ p, boundedLayer l

private theorem boundedRename [DecidableEq W] [DecidableEq V] (e : W ↪ V) {l : Layer W} (h : boundedLayer l) :
    boundedLayer (l.rename e) := by
  intro g hg; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
  have ok := h z hz
  cases z <;> exact ok

private theorem boundedPair [DecidableEq W] [DecidableEq V] {l : Layer W} {r : Layer V}
    (hl : boundedLayer l) (hr : boundedLayer r) : boundedLayer (parallelLayer l r) := by
  intro g hg; rcases List.mem_append.mp hg with h|h
  · exact boundedRename Function.Embedding.inl hl g h
  · exact boundedRename Function.Embedding.inr hr g h

private theorem boundedIdle [DecidableEq W] : boundedLayer (idle : Layer W) := fun _ h => (List.not_mem_nil h).elim

private theorem boundedParallel [DecidableEq W] [DecidableEq V] {p : Program W} {q : Program V}
    (a : bounded p) (b : bounded q) : bounded (parallel p q) := by
  induction p generalizing q with
  | nil =>
    intro l h; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact boundedPair boundedIdle (b r hr)
  | cons l p ih =>
    have ok := a l (List.mem_cons_self ..)
    have tail : bounded p := fun u hu => a u (List.mem_cons_of_mem _ hu)
    cases q with
    | nil =>
      intro u hu; rcases List.mem_cons.mp hu with rfl|h
      · exact boundedPair ok boundedIdle
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
        exact boundedPair (tail r hr) boundedIdle
    | cons r q =>
      intro u hu; rcases List.mem_cons.mp hu with rfl|h
      · exact boundedPair ok (b r (List.mem_cons_self ..))
      · exact ih tail (fun z hz => b z (List.mem_cons_of_mem _ hz)) u h

private theorem phase_bounded (l : Layer (Fin n)) : bounded (phaseClock l) := by
  classical
  let W := fun _ : Fin n => Part
  have local_ok : bounded localPhase := by
    have all : localPhase.all (fun p => p.gates.all boundedGate) = true := by decide
    exact fun a ha g hg => List.all_eq_true.mp (List.all_eq_true.mp all a ha) g hg
  have together (xs : List (Fin n)) : bounded (runTogether W (fun _ => localPhase) xs) := by
    induction xs with
    | nil => exact fun _ h => (List.not_mem_nil h).elim
    | cons i xs ih => exact boundedParallel local_ok ih
  intro u hu
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact boundedRename _ (boundedParallel (together _) (fun _ h => (List.not_mem_nil h).elim) r hr)

private theorem clock_bounded (l : Layer (Fin n)) (hl : boundedLayer l) : bounded (clock l) := by
  have keep : boundedLayer (selected (fun _ => false) l) := fun g hg => hl g (List.mem_filter.mp hg).1
  have cf : bounded (cliff l) := boundedParallel (fun k hk => (List.mem_singleton.mp hk) ▸ keep)
    (fun _ h => (List.not_mem_nil h).elim)
  intro r hr; rcases List.mem_append.mp hr with h|h
  · exact boundedParallel cf (fun _ hn => (List.not_mem_nil hn).elim) r h
  · exact phase_bounded l r h

theorem program_ordinary (p : Program (Fin n)) (h : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) :
    ∀ r ∈ program p, ∀ g ∈ r.gates, Seed.ordinary g := by
  have valid (l : Layer (Fin n)) (hl : l ∈ p) : boundedLayer l := by
    intro g hg; have yes := h l hl g hg; cases g <;> simp_all [Seed.ordinary,boundedGate]
  intro r hr g hg
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
  obtain ⟨l,hl,hz⟩ := List.mem_flatMap.mp hz
  have ok := boundedRename (number n).toEmbedding (clock_bounded l (valid l hl) z hz) g hg
  cases g <;> simp_all [Seed.ordinary,boundedGate]

theorem program_depth (p : Program (Fin n)) : depth (program p) ≤ 76 * p.length := by
  simpa only [program,depth,List.length_map] using compile_depth p

end
end DepthReduction.Circuit.OrdinaryFlag

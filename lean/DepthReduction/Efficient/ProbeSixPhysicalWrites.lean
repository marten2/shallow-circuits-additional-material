module

public import DepthReduction.Efficient.ProbeSixPhysicalMatrix
public import DepthReduction.WriterSupport

/-! # Fourier contraction on the optimized physical write register -/

@[expose] public section
namespace DepthReduction.Efficient.ProbeSix.PhysicalWrites

open Bank Junction Pairing Pairing.RoundWriteKernel Circuit Circuit.CutKernel
open Paper.Composition TerminalChain NativeBank Slots
open PhysicalMatrix

noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private def bankAddresses (b : JointWrites.JunctionBank) : List Wire :=
  b.rows.flatMap Row.targets ++ b.outputs.map Prod.snd

private theorem allocated_addresses (bs : Stages) (w : Wire) :
    allocated bs w ↔ w ∈ bs.flatMap bankAddresses := by
  simp [allocated,bankAddresses,List.mem_flatMap,Pairing.Fourier.targetNames]

private theorem block_ports {A : Type} [DecidableEq A] (outer inner : A → Bool)
    (ls rs : List (OldSite A)) (opt paper : Frames A) :
    ((Efficient.block outer inner ls rs opt).outputs.map Prod.snd) =
      ((makeBlock outer inner ls rs paper).outputs.map Prod.snd) := by
  simp only [WriteKernel.optimized_outputs,TerminalWrites.block_outputs,List.map_append,TerminalWrites.record_ports]

private theorem block_targets {A : Type} [DecidableEq A] (outer inner : A → Bool)
    (ls rs : List (OldSite A)) (opt paper : Frames A) :
    (Efficient.block outer inner ls rs opt).rows.flatMap Row.targets =
      (makeBlock outer inner ls rs paper).rows.flatMap Row.targets := by
  rw [WriteKernel.optimized_targets]
  simp only [makeBlock,assembleBlock,List.flatMap_append,List.flatMap_assoc,List.flatMap_map]
  rfl

private theorem layout_addresses {A : Type} [DecidableEq A] (cut : ℕ → A → Bool)
    (ps : List (Poly A)) (k : ℕ) (opt paper : Block A)
    (carry : opt.outputs.map Prod.snd = paper.outputs.map Prod.snd) :
    (WriteKernel.layout cut k opt ps).flatMap bankAddresses =
      (JointWrites.layout cut k paper ps).flatMap bankAddresses := by
  induction ps using List.twoStepInduction generalizing k opt paper with
  | nil => simpa only [WriteKernel.layout,JointWrites.layout,List.flatMap_cons,List.flatMap_nil,
      bankAddresses,List.nil_append,List.append_nil] using carry
  | singleton l =>
      simp only [WriteKernel.layout,JointWrites.layout,List.flatMap_cons,List.flatMap_nil,
        bankAddresses,List.nil_append,List.append_nil,carry]
      rw [block_targets _ _ _ _ opt.outgoing paper.outgoing,
        block_ports _ _ _ _ opt.outgoing paper.outgoing]
  | cons_cons l r ps ih =>
      simp only [WriteKernel.layout,JointWrites.layout,List.flatMap_cons,bankAddresses,carry]
      rw [block_targets _ _ _ _ opt.outgoing paper.outgoing,
        ih _ _ _ (block_ports _ _ _ _ opt.outgoing paper.outgoing)]

private theorem allocated_optimized {A : Type} [DecidableEq A] (cut : ℕ → A → Bool)
    (ps : List (Poly A)) (w : Wire) :
    allocated (WriteKernel.stages cut ps) w ↔ allocated (RoundWriteKernel.stages cut ps) w := by
  rw [allocated_addresses,allocated_addresses]
  exact congrArg (w ∈ ·) (layout_addresses cut ps 0 _ _ rfl) ▸ Iff.rfl

variable (s : RoundState)

abbrev Vars := Variables (banks s)
abbrev AllChoices := (i : Clock (banks s)) → Choices ((banks s).get i)

theorem name_in_fresh (v : Vars s) :
    name (banks s) v ∈ Pairing.RoundLayout.names s.chain.banks s.chain.cut := by
  have a : allocated (banks s) (name (banks s) v) :=
    (allocated_iff _ _).2 ⟨v,rfl⟩
  obtain ⟨u,hu⟩ := (allocated_iff _ _).1
    ((allocated_optimized s.chain.cut s.chain.banks _).1 a)
  rw [← hu]
  exact name_in_names s.chain.banks s.chain.cut u

def oldAddress : Vars s ↪ s.fresh.Wire where
  toFun v := .inl ⟨name (banks s) v,name_in_fresh s v⟩
  inj' _ _ h := names_injective _ (WriteKernel.address_scope s.chain.cut s.chain.banks)
    (congrArg Subtype.val (Sum.inl.inj h))

def address : Vars s ↪ PhysicalWire s :=
  (oldAddress s).trans (terminalEmbed s)

def initialTargets : Finset (PhysicalWire s) := Finset.univ.map (address s)

open Pairing.RoundWriteClocks in
theorem initial_targets (s : RoundState) :
    initialTargets s = (targets s.chain.banks s.chain.cut startBit).map (terminalEmbed s) := by
  rw [initialTargets,address,← Finset.map_map]
  congr 1
  ext q
  rw [mem_targets]
  constructor
  · intro hit
    obtain ⟨⟨i,t|w⟩,_,rfl⟩ := Finset.mem_map.mp hit
    · have tag := terminal_port (banks s) (WriteKernel.address_scope s.chain.cut s.chain.banks) i t
      change startBit (TerminalWrites.port _ t) = true
      generalize TerminalWrites.port ((banks s).get i).outputs t = q at tag ⊢
      cases q <;> simp_all [terminalTime,startBit]
    · have tag := private_port (banks s) (WriteKernel.address_scope s.chain.cut s.chain.banks) i w
      change startBit w.val = true
      obtain ⟨w,hw⟩ := w
      cases w <;> simp_all [privateTime,startBit]
  · intro start
    obtain w|q := q
    · have step := (start_named_iff s.chain.banks s.chain.cut w.val start).1 w.property
      have alloc := (allocated_iff _ _).2 step
      obtain ⟨v,hv⟩ := (allocated_iff _ _).1
        ((allocated_optimized s.chain.cut s.chain.banks w.val).2 alloc)
      exact Finset.mem_map.mpr ⟨v,Finset.mem_univ _,congrArg Sum.inl (Subtype.ext hv)⟩
    · cases start


abbrev offWrite := {w : PhysicalWire s // w ∉ Set.range (address s)}

def complete : Vars s ⊕ offWrite s ≃ PhysicalWire s :=
  (Equiv.sumCongr (Equiv.ofInjective _ (address s).injective) (Equiv.refl _)).trans (Equiv.sumCompl _)

def bits (a : AllChoices s) (v : Vars s) := v.2.elim (a v.1).1 (a v.1).2

def put (base : PhysicalWire s → Bool) (a : AllChoices s) :=
  Function.extend (address s) (bits s a) base

theorem put_at (base : PhysicalWire s → Bool) (a : AllChoices s) (v : Vars s) :
    put s base a (address s v) = bits s a v := (address s).injective.extend_apply ..

theorem put_else (base : PhysicalWire s → Bool) (a : AllChoices s) (q : offWrite s) :
    put s base a q.val = base q.val := Function.extend_apply' _ _ _ q.property

@[simp] theorem raw_address (out : PhysicalWire s → Bool) (v : Vars s) :
    raw s out (name (banks s) v) = out (address s v) :=
  raw_named s out ⟨_,Finset.mem_union_left _ (Finset.mem_union_left _ (name_in_fresh s v))⟩

private theorem raw_put (base : PhysicalWire s → Bool) (a : AllChoices s) :
    raw s (put s base a) = input (banks s) a (raw s base) := by
  classical
  funext w
  by_cases own : w ∈ Set.range (name (banks s))
  · obtain ⟨v,rfl⟩ := own
    rw [raw_address,put_at,input,
      (names_injective _ (WriteKernel.address_scope s.chain.cut s.chain.banks)).extend_apply]
    rfl
  · rw [show input (banks s) a (raw s base) w = raw s base w from
      Function.extend_apply' _ _ _ own]
    unfold raw
    split
    · rename_i hw
      apply put_else s base a ⟨.inr (.inl (.inl (.inl ⟨w,hw⟩))),?_⟩
      rintro ⟨v,e⟩
      exact own ⟨v,congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj e))))⟩
    · rfl

open Pairing.RoundWriteClocks in
private theorem readout_mem (v : Vars s) : address s v ∈ cuts s ∪ terminalTargets s := by
  classical
  obtain ⟨i,t|w⟩ := v
  · apply Finset.mem_union_right
    apply Finset.mem_map.mpr
    refine ⟨oldAddress s ⟨i,.inl t⟩,(mem_targets _ _ _ _).mpr ?_,rfl⟩
    have tag := terminal_port (banks s) (WriteKernel.address_scope s.chain.cut s.chain.banks) i t
    change endBit (TerminalWrites.port _ t) = true
    generalize TerminalWrites.port ((banks s).get i).outputs t = r at tag ⊢
    cases r <;> simp_all [terminalTime,endBit]
  · apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,i.val+1,by omega,i.isLt,?_⟩
    have tag := private_port (banks s) (WriteKernel.address_scope s.chain.cut s.chain.banks) i w
    change nextCut (i.val+1) w.val = true
    obtain ⟨r,hr⟩ := w
    cases r <;> simp_all [privateTime,nextCut]

def weight (T : Finset (PhysicalWire s)) (x y : PhysicalWire s → Bool) (q : PhysicalWire s) :=
  if q ∈ T then scale * Slots.phase (x q && y q) else if y q = x q then 1 else 0

def remainder (base out : PhysicalWire s → Bool) :=
  ∏ q : offWrite s, weight s (cuts s ∪ terminalTargets s) base out q.val

private theorem normalization (base out : PhysicalWire s → Bool) (a : AllChoices s) :
    scale ^ Fintype.card (Vars s) * entries (cuts s ∪ terminalTargets s) (put s base a) out =
      (∏ i : Clock (banks s), writeWeight ((banks s).get i) (raw s out) (a i)) * remainder s base out := by
  classical
  let T := cuts s ∪ terminalTargets s
  let f := weight s T (put s base a) out
  change _ * (∏ q, f q) = _
  rw [← (complete s).prod_comp f,Fintype.prod_sum_type,←mul_assoc]
  have pass : (∏ q : offWrite s, f (complete s (.inr q))) = remainder s base out := by
    apply Finset.prod_congr rfl
    intro q _
    change weight s T (put s base a) out q.val = _
    simp only [weight,put_else]
    rfl
  rw [pass]
  congr 1
  rw [← Finset.card_univ (α := Vars s),← Finset.prod_const,← Finset.prod_mul_distrib]
  let g (v : Vars s) := scale * scale * Slots.phase (out (address s v) && bits s a v)
  have each (v : Vars s) : scale * f (complete s (.inl v)) = g v := by
    change scale * weight s T (put s base a) out (address s v) = _
    simp only [weight,T,readout_mem,ite_true,put_at,g,Bool.and_comm,mul_assoc]
  simp only [each]
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_sum_type]
  unfold writeWeight TerminalWrites.Fourier Junction.Fourier.kernel
  congr 1
  · apply Finset.prod_congr rfl
    intro t _
    exact congrArg (fun c => scale * scale * Slots.phase (c && (a i).1 t))
      (raw_address s out ⟨i,.inl t⟩).symm
  · apply Finset.prod_congr rfl
    intro w _
    exact congrArg (fun c => scale * scale * Slots.phase (c && (a i).2 w))
      (raw_address s out ⟨i,.inr w⟩).symm


private theorem entries_nonzero_of_remainder (base out : PhysicalWire s → Bool)
    (nonzero : remainder s base out ≠ 0) : entries (cuts s ∪ terminalTargets s) base out ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro q _
  by_cases hit : q ∈ cuts s ∪ terminalTargets s
  · have scale_ne : scale ≠ 0 := by
      intro h
      have sq := scale_sq
      rw [h,zero_mul] at sq
      norm_num at sq
    cases base q && out q <;> simp [hit,Slots.phase,scale_ne]
  · have h : q ∉ Set.range (address s) := by
      rintro ⟨v,rfl⟩
      exact hit (readout_mem s v)
    exact (Finset.prod_ne_zero_iff.mp nonzero) ⟨q,h⟩ (Finset.mem_univ _)

private theorem stationary_of_remainder (base out : PhysicalWire s → Bool)
    (nonzero : remainder s base out ≠ 0) : WriteKernel.Stationary (raw s base) (raw s out) :=
  stationary_of_nonzero_entries s (entries_nonzero_of_remainder s base out nonzero)

open scoped Classical in
def graphWeight (base out : PhysicalWire s → Bool) :=
  (if ∀ i : Clock (banks s), Supported ((banks s).get i) (raw s out) (raw s out) then
      ∏ i : Clock (banks s), Slots.phase (Preparation.External.weightedGraph
        ((banks s).get i).rows (raw s out) (raw s base))
    else 0) * remainder s base out

/-- Sum the normalized computational columns indexed by the actual
private and terminal write targets. -/
theorem sum_writes (base out : PhysicalWire s → Bool) :
    (∑ a : AllChoices s, scale ^ Fintype.card (Vars s) *
      run (physicalTerminalRead s) (execute (physicalSteps s) (basis (put s base a))) out) =
      graphWeight s base out := by
  classical
  calc
    _ = (∑ a : AllChoices s,
        ∏ i : Clock (banks s), writeWeight ((banks s).get i) (raw s out) (a i) *
          Slots.phase (Bank.eval ((banks s).get i).bank (mixed i.val (input (banks s) a (raw s base)) (raw s out)))) *
        remainder s base out := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [terminal_matrix, mul_left_comm, normalization]
      unfold PhysicalMatrix.diagonal
      rw [raw_put,Finset.prod_mul_distrib]
      ring
    _ = _ := by
      unfold graphWeight
      by_cases h : remainder s base out = 0
      · rw [h,mul_zero,mul_zero]
      · rw [WriteKernel.fixed_transcript s.chain.cut s.chain.banks (stationary_of_remainder s base out h)]

open Pairing.RoundWriteClocks in
def initialWrite : Program (PhysicalWire s) :=
  (parallel ([] : Program s.old.Wire) (prepare s.chain.banks s.chain.cut)).map
    (Layer.rename (oldOnPhysical s))

theorem enter_decompose (s : RoundState) :
    physicalEnter s = initialWrite s ++ s.entrance.map (Layer.rename (oldOnPhysical s)) :=
  List.map_append ..

open Pairing.RoundWriteClocks in
private theorem initial_write_matrix (base out : PhysicalWire s → Bool) :
    run (initialWrite s) (basis base) out = entries (initialTargets s) base out := by
  classical
  let T : Finset s.fresh.Wire := targets s.chain.banks s.chain.cut startBit
  let qs := T.toList.map (terminalEmbed s)
  let chosen : Finset s.fresh.Wire := Finset.univ.filter (fun w => decide (w ∈ T) = true)
  have filter_eq : chosen = T := by ext w; simp [chosen]
  have sweep_eq : run (initialWrite s) (basis base) =
      sweep (qs.map Gate.H) (basis base) := by
    change sweep ((chosen.toList.map Gate.H).map (Gate.rename Function.Embedding.inr) |>.map
      (Gate.rename (oldOnPhysical s))) (basis base) = _
    rw [filter_eq]
    simp only [qs,List.map_map]
    rfl
  have base_eq : entries ∅ base = basis base := by
    funext w
    simp [entries,basis,Finset.prod_ite_zero,funext_iff]
  have set_eq : qs.toFinset = initialTargets s := by
    rw [initial_targets]
    ext w
    simp [qs,T]
  have nd : qs.Nodup := T.nodup_toList.map (terminalEmbed s).injective
  have h := congrFun (on_cuts ∅ qs nd (by simp) (fun _ => 1) base) out
  simpa only [sweep_eq,one_mul,Finset.empty_union,base_eq,set_eq] using h

def recover (out : PhysicalWire s → Bool) : AllChoices s := fun i =>
  (fun t => out (address s ⟨i,.inl t⟩),fun p => out (address s ⟨i,.inr p⟩))

private theorem recover_put (base : PhysicalWire s → Bool) (a : AllChoices s) :
    recover s (put s base a) = a := by
  funext i
  apply Prod.ext <;> funext t <;> simp [recover,put_at,bits]

theorem initial_column (base : PhysicalWire s → Bool) (clean : ∀ v, base (address s v) = false) :
    run (initialWrite s) (basis base) =
      ∑ a : AllChoices s, (scale ^ Fintype.card (Vars s)) • basis (put s base a) := by
  classical
  funext y
  rw [initial_write_matrix]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  let a₀ := recover s y
  by_cases same : ∀ q : offWrite s, y q.val = base q.val
  · have eq : y = put s base a₀ := by
      funext q
      by_cases hit : q ∈ Set.range (address s)
      · obtain ⟨v,rfl⟩ := hit
        rw [put_at]
        rcases v with ⟨i,t|p⟩ <;> rfl
      · exact (same ⟨q,hit⟩).trans (put_else s base a₀ ⟨q,hit⟩).symm
    rw [Finset.sum_eq_single a₀]
    · rw [basis,ite_eq_left eq,mul_one]
      let f := weight s (initialTargets s) base y
      change (∏ q, f q) = _
      rw [← (complete s).prod_comp f,Fintype.prod_sum_type]
      have take (v : Vars s) : f (complete s (.inl v)) = scale := by
        change weight s (initialTargets s) base y (address s v) = _
        have h : address s v ∈ initialTargets s := Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩
        simp [weight,h,clean,Slots.phase]
      have rest (q : offWrite s) : f (complete s (.inr q)) = 1 := by
        change weight s (initialTargets s) base y q.val = _
        have h : q.val ∉ initialTargets s := fun hit => q.property (by simpa [initialTargets] using hit)
        simp [weight,h,same q]
      simp [take,rest]
    · intro a _ ne
      have neq : y ≠ put s base a := by
        intro h
        exact ne (recover_put s base a ▸ (congrArg (recover s) h).symm)
      simp [basis,neq]
    · simp
  · obtain ⟨q,ne⟩ : ∃ q : offWrite s, y q.val ≠ base q.val := by simpa using same
    have h : q.val ∉ initialTargets s := fun hit => q.property (by simpa [initialTargets] using hit)
    have zero : entries (initialTargets s) base y = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ q.val) (by simp [h,ne])
    rw [zero,eq_comm]
    apply Finset.sum_eq_zero
    intro a _
    have neq : y ≠ put s base a := fun h => ne ((congrFun h q.val).trans (put_else s base a q))
    simp [basis,neq]

/-- Apply the physical initial clock, banks, and terminal readout to a clean
column. The remaining signs use the fixed final transcript. -/
theorem clean_column (base out : PhysicalWire s → Bool) (clean : ∀ v, base (address s v) = false) :
    run (physicalTerminalRead s) (execute (physicalSteps s) (run (initialWrite s) (basis base))) out =
      graphWeight s base out := by
  let L := (linearRun (physicalTerminalRead s)).comp (executeLinear (physicalSteps s))
  have as_apply (η : Ket (PhysicalWire s)) :
      L η = run (physicalTerminalRead s) (execute (physicalSteps s) η) := by
    simp [L,linearRun_apply,executeLinear_apply]
  rw [← as_apply,initial_column s base clean,map_sum]
  simp only [map_smul]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,as_apply]
  exact sum_writes s base out


/-- All untouched data bits agree on every nonzero coefficient of the
contracted round. -/
theorem old_word_of_nonzero (base out : PhysicalWire s → Bool)
    (nonzero : graphWeight s base out ≠ 0) : base ∘ Sum.inl = out ∘ Sum.inl := by
  exact old_word_of_nonzero_entries s (entries_nonzero_of_remainder s base out (mul_ne_zero_iff.mp nonzero).2)

/-- Contract an arbitrary state supported on words with initially zero
write targets, including correlated resource and spectator records. -/
theorem clean_amplitude (φ : Ket (PhysicalWire s)) (out : PhysicalWire s → Bool)
    (clean : ∀ x, φ x ≠ 0 → ∀ v, x (address s v) = false) :
    run (physicalTerminalRead s) (execute (physicalSteps s) (run (initialWrite s) φ)) out =
      ∑ x, φ x * graphWeight s x out := by
  classical
  let L := (linearRun (physicalTerminalRead s)).comp ((executeLinear (physicalSteps s)).comp
    (linearRun (initialWrite s)))
  have as_apply (η : Ket (PhysicalWire s)) :
      L η = run (physicalTerminalRead s) (execute (physicalSteps s) (run (initialWrite s) η)) := by
    simp [L,linearRun_apply,executeLinear_apply]
  have expand : φ = ∑ x, φ x • basis x := by
    funext w
    simp [Finset.sum_apply,basis,mul_ite]
  rw [← as_apply]
  conv_lhs => rw [expand,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : φ x = 0
  · simp [h]
  · rw [as_apply,clean_column s x out (clean x h)]

end
end DepthReduction.Efficient.ProbeSix.PhysicalWrites

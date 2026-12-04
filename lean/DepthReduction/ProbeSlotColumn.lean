module

public import DepthReduction.SiteProbeProduct

/-! # Placing the probe site tensors inside the native slotted block circuits -/

@[expose] public section
namespace DepthReduction.Circuit.FamilyPreparation
open NativeBank
noncomputable section
variable {I B : Type} (W : I → Type) (addr : ((i : I) × W i) ↪ B) (ids : List I) (nd : ids.Nodup)

private theorem index_all {i : I} (w : W i) : ∀ xs : List I, i ∈ xs → ∃ v, index W xs v = ⟨i,w⟩
  | [], h => by cases h
  | a::xs, h => by
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨.inl w,rfl⟩
    · obtain ⟨v,eq⟩ := index_all w xs h; exact ⟨.inr v,eq⟩

theorem complete_range (all : ∀ i, i ∈ ids) : Set.range (embedding W addr ids nd) = Set.range addr := by
  ext w; constructor
  · rintro ⟨v,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨⟨i,z⟩,rfl⟩
    obtain ⟨v,eq⟩ := index_all W z ids (all i)
    exact ⟨v,congrArg addr eq⟩

open scoped Classical in
theorem idle_full (all : ∀ i, i ∈ ids) (x y : B → Bool) :
    idleEntry W addr ids nd x y = if ∀ w ∉ Set.range addr, y w = x w then 1 else 0 := by
  unfold idleEntry basis
  have iff : (fun q : Unused W addr ids nd => y q.val) = (fun q => x q.val) ↔ ∀ w ∉ Set.range addr, y w = x w := by
    rw [funext_iff]
    constructor
    · intro h w out; exact h ⟨w,by rwa [complete_range W addr ids nd all]⟩
    · intro h q
      exact h q.val ((complete_range W addr ids nd all) ▸ q.property)
  simp only [iff]

theorem relabel_product (f : (i : I) → Ket (W i)) (x y : B → Bool) :
    relabel (layout W addr ids nd) (tensor (product W f ids) (basis (fun q : Unused W addr ids nd => x q.val))) y =
    (ids.map (fun i => f i (fun z => y (addr ⟨i,z⟩)))).prod * idleEntry W addr ids nd x y :=
  congrArg (· * idleEntry W addr ids nd x y) (product_value W ids f (y ∘ addr))

end
end DepthReduction.Circuit.FamilyPreparation

namespace DepthReduction.Pairing.RoundLayout
open Bank Circuit FamilyPreparation NativeBank
noncomputable section
variable {A : Type} [DecidableEq A] (ps : List (Poly A)) (cut : ℕ → A → Bool)

abbrev Extra (b : PairIndex ps) := Preparation.Port (innerCut ps cut b) (leftSites ps b) (rightSites ps b) ⊕ BlockWork ps cut b

def extra (b : PairIndex ps) : Extra ps cut b → blockFamily ps cut b := Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr

def rawState (b : PairIndex ps) (x : Fresh ps cut → Bool) :=
  run (localProbe ps cut b) (basis (fun q => x (rawBlocks ps cut ⟨b,q⟩)))

def blockInput (b : PairIndex ps) (x : Fresh ps cut → Bool) : Ket (blockFamily ps cut b) := fun z =>
  rawState ps cut b x (fun q => z (.inl (.inl q))) *
  basis (fun q => x (blockRegisters ps cut ⟨b,extra ps cut b q⟩)) (z ∘ extra ps cut b)

private theorem range_extra (b : PairIndex ps) (w : Extra ps cut b) :
    blockRegisters ps cut ⟨b,extra ps cut b w⟩ ∉ Set.range (rawBlocks ps cut) := by
  rintro ⟨⟨b',r⟩,eq⟩
  have h := (blockRegisters ps cut).injective
    (show blockRegisters ps cut ⟨b',.inl (.inl r)⟩ = blockRegisters ps cut ⟨b,extra ps cut b w⟩ from eq)
  rcases w with p|wk <;> cases h

private theorem indicator_and (P Q : Prop) (dp : Decidable P) (dq : Decidable Q) (db : Decidable (P ∧ Q)) :
    (@ite ℂ (P ∧ Q) db 1 0) = (@ite ℂ P dp 1 0) * (@ite ℂ Q dq 1 0) := by
  by_cases p : P <;> by_cases q : Q <;> simp [p,q]

set_option maxHeartbeats 900000 in
private theorem delta (x y : Fresh ps cut → Bool) :
    let ids := List.finRange ((ps.length+1)/2)
    let nd := List.nodup_finRange ((ps.length+1)/2)
    idleEntry (RawBlock ps cut) (rawBlocks ps cut) ids nd x y =
    (ids.map (fun b => basis (fun w => x (blockRegisters ps cut ⟨b,extra ps cut b w⟩))
      (fun w => y (blockRegisters ps cut ⟨b,extra ps cut b w⟩)))).prod *
      idleEntry (blockFamily ps cut) (blockRegisters ps cut) ids nd x y := by
  classical
  intro ids nd
  let good (b : PairIndex ps) := ∀ w, y (blockRegisters ps cut ⟨b,extra ps cut b w⟩) = x (blockRegisters ps cut ⟨b,extra ps cut b w⟩)
  let goodRaw := ∀ w ∉ Set.range (rawBlocks ps cut), y w = x w
  let goodBlock := ∀ w ∉ Set.range (blockRegisters ps cut), y w = x w
  have iff : goodRaw ↔ (∀ b, good b) ∧ goodBlock := by
    constructor
    · intro h; refine ⟨fun b w => h _ (range_extra ps cut b w),?_⟩
      intro w outside
      apply h w; rintro ⟨⟨b,q⟩,rfl⟩; exact outside ⟨⟨b,.inl (.inl q)⟩,rfl⟩
    · rintro ⟨inside,rest⟩ w out
      by_cases hit : w ∈ Set.range (blockRegisters ps cut)
      · obtain ⟨⟨b,(q|p)|wk⟩,rfl⟩ := hit
        · exact False.elim (out ⟨⟨b,q⟩,rfl⟩)
        · exact inside b (.inl p)
        · exact inside b (.inr wk)
      · exact rest w hit
  have avail (b : PairIndex ps) : b ∈ ids := List.mem_finRange _
  rw [idle_full _ _ _ _ avail,idle_full _ _ _ _ avail]
  have col (b : PairIndex ps) : basis (fun w => x (blockRegisters ps cut ⟨b,extra ps cut b w⟩))
       (fun w => y (blockRegisters ps cut ⟨b,extra ps cut b w⟩)) = if good b then 1 else 0 := by
    simp only [basis,good,funext_iff]
  simp only [col]
  have p (bs : List (PairIndex ps)) : (bs.map (fun b => if good b then (1:ℂ) else 0)).prod =
      if ∀ b ∈ bs, good b then 1 else 0 := by
    induction bs with
    | nil => simp
    | cons b bs ih => rw [List.map_cons,List.prod_cons,ih]; by_cases g : good b <;> simp [g]
  rw [p]
  have both : (∀ w ∉ Set.range (rawBlocks ps cut), y w = x w) ↔
      (∀ b ∈ ids, good b) ∧ (∀ w ∉ Set.range (blockRegisters ps cut), y w = x w) :=
    iff.trans (and_congr_left (fun _ => ⟨fun hh b _ => hh b,fun hh b => hh b (avail b)⟩))
  simp only [both]
  exact indicator_and _ _ _ _ _

theorem probe_block_input (x : Fresh ps cut → Bool) :
    let ids := List.finRange ((ps.length+1)/2)
    let e := FamilyPreparation.layout (blockFamily ps cut) (blockRegisters ps cut) ids (List.nodup_finRange _)
    run (probeStage ps cut) (basis x) = relabel e
      (tensor (product (blockFamily ps cut) (fun b => blockInput ps cut b x) ids) (basis fun q => x q.val)) := by
  funext y
  rw [relabel_product]
  apply (program_entry (RawBlock ps cut) (rawBlocks ps cut) _ _ (localProbe ps cut) x y).trans
  rw [entry,delta]
  simp only [blockInput,List.prod_map_mul,mul_assoc]
  rfl

def slottedColumn (b : PairIndex ps) (x : Fresh ps cut → Bool) : Ket (blockFamily ps cut b) :=
  run (Preparation.slottedPaper (innerCut ps cut b) (leftSites ps b) (rightSites ps b)) (blockInput ps cut b x)

/-- The two spatial stages use the same actual block. All wires outside
those blocks, including the Choi input halves, retain their sign resource
basis values. -/
theorem probe_slot_column (x y : Fresh ps cut → Bool) :
    let ids := List.finRange ((ps.length+1)/2)
    run (blockStage ps cut) (run (probeStage ps cut) (basis x)) y =
      (ids.map (fun b => slottedColumn ps cut b x (fun w => y (blockRegisters ps cut ⟨b,w⟩)))).prod *
        idleEntry (blockFamily ps cut) (blockRegisters ps cut) ids (List.nodup_finRange _) x y := by
  dsimp only
  rw [probe_block_input]
  unfold blockStage
  rw [program_exact,relabel_product]
  rfl

end
end DepthReduction.Pairing.RoundLayout

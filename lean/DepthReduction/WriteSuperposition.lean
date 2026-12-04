module

public import DepthReduction.ReadWriteMatrix
public import DepthReduction.RoundWriteNames

/-! # Plus-input Fourier contraction for a complete physical pass -/

@[expose] public section
namespace DepthReduction.Pairing.NamedWriteMatrix
open Bank Circuit TerminalChain NativeBank CutKernel Paper.Composition RoundWriteKernel Slots
noncomputable section
variable (s : RoundState)

abbrev Vars := Variables (banks s)
abbrev AllChoices := (i : Clock (banks s)) → Choices ((banks s).get i)

def address : Vars s ↪ s.fresh.Wire where
  toFun v := .inl ⟨name (banks s) v,name_in_names s.chain.banks s.chain.cut v⟩
  inj' _ _ eq := names_injective _ (address_scope s.chain.cut s.chain.banks) (congrArg Subtype.val (Sum.inl.inj eq))

abbrev offWrite := {q : s.fresh.Wire // q ∉ Set.range (address s)}

def complete : Vars s ⊕ offWrite s ≃ s.fresh.Wire :=
  (Equiv.sumCongr (Equiv.ofInjective _ (address s).injective) (Equiv.refl _)).trans (Equiv.sumCompl _)

def bits (a : AllChoices s) (v : Vars s) := v.2.elim (a v.1).1 (a v.1).2

def put (base : s.fresh.Wire → Bool) (a : AllChoices s) :=
  Function.extend (address s) (bits s a) base

theorem put_at (base : s.fresh.Wire → Bool) (a : AllChoices s) (v : Vars s) :
    put s base a (address s v) = bits s a v := (address s).injective.extend_apply ..

theorem put_else (base : s.fresh.Wire → Bool) (a : AllChoices s) (q : offWrite s) :
    put s base a q.val = base q.val := Function.extend_apply' _ _ _ q.property

private theorem rawPut (base : s.fresh.Wire → Bool) (a : AllChoices s) :
    raw s (into s (put s base a)) = input (banks s) a (raw s (into s base)) := by
  classical
  funext w
  by_cases own : w ∈ Set.range (name (banks s))
  · obtain ⟨v,rfl⟩ := own
    have known := name_in_names s.chain.banks s.chain.cut v
    unfold raw
    split
    · rw [input,(names_injective _ (address_scope s.chain.cut s.chain.banks)).extend_apply]
      exact put_at s base a v
    · contradiction
  · have keep : input (banks s) a (raw s (into s base)) w = raw s (into s base) w :=
      Function.extend_apply' _ _ _ own
    rw [keep]
    unfold raw; split
    · rename_i hw
      apply put_else s base a ⟨.inl ⟨w,hw⟩,?_⟩
      rintro ⟨q,eq⟩
      exact own ⟨q,congrArg Subtype.val (Sum.inl.inj eq)⟩
    · rfl

private theorem atCut (v : Vars s) : address s v ∈ internal s ∪ terminal s := by
  classical
  obtain ⟨i,t|w⟩ := v
  · apply Finset.mem_union_right
    apply (RoundWriteClocks.mem_targets ..).mpr
    have tag := terminal_port (banks s) (address_scope s.chain.cut s.chain.banks) i t
    change RoundWriteClocks.endBit (TerminalWrites.port _ t) = true
    generalize TerminalWrites.port ((banks s).get i).outputs t = q at tag ⊢
    cases q <;> simp_all [terminalTime,RoundWriteClocks.endBit]
  · apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,i.val+1,by omega,i.isLt,?_⟩
    have tag := private_port (banks s) (address_scope s.chain.cut s.chain.banks) i w
    change nextCut (i.val+1) w.val = true
    rcases w with ⟨q,hq⟩; cases q <;> simp_all [privateTime,nextCut]

def boundaryWeight (set : Finset s.fresh.Wire) (x y : s.fresh.Wire → Bool) (q : s.fresh.Wire) :=
  if q ∈ set then scale * phase (x q && y q) else if y q = x q then 1 else 0

def remainder (base out : s.fresh.Wire → Bool) :=
  ∏ q : offWrite s, boundaryWeight s (internal s ∪ terminal s) base out q.val

/-- The contribution from the two normalized H entries at each written
coordinate splits off from every untouched spectator, slot, and resource. -/
private theorem normalization (base out : s.fresh.Wire → Bool) (a : AllChoices s) :
    scale ^ Fintype.card (Vars s) * entries (internal s ∪ terminal s) (put s base a) out =
      (∏ i : Clock (banks s), writeWeight ((banks s).get i) (raw s (into s out)) (a i)) * remainder s base out := by
  classical
  let T := internal s ∪ terminal s
  let f := boundaryWeight s T (put s base a) out
  change _ * (∏ q, f q) = _
  rw [← (complete s).prod_comp f,Fintype.prod_sum_type,←mul_assoc]
  have pass : (∏ q : offWrite s, f (complete s (.inr q))) = remainder s base out := by
    apply Finset.prod_congr rfl; intro q _
    change boundaryWeight s T (put s base a) out q.val = _
    simp only [boundaryWeight,put_else]; rfl
  rw [pass]; congr 1
  rw [← Finset.card_univ (α := Vars s),← Finset.prod_const,← Finset.prod_mul_distrib]
  let g (v : Vars s) := scale * scale * phase (out (address s v) && bits s a v)
  have each (v : Vars s) : scale * f (complete s (.inl v)) = g v := by
    change scale * boundaryWeight s T (put s base a) out (address s v) = _
    simp only [boundaryWeight,T,atCut,ite_true,put_at,g,Bool.and_comm,mul_assoc]
  simp only [each]
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl; intro i _
  rw [Fintype.prod_sum_type]; unfold writeWeight TerminalWrites.Fourier Junction.Fourier.kernel
  have known (v : Vars s) : raw s (into s out) (name (banks s) v) = out (address s v) := by
    have h := name_in_names s.chain.banks s.chain.cut v
    unfold raw
    split <;> rfl
  congr 1
  · apply Finset.prod_congr rfl; intro t _
    exact congrArg (fun c => scale * scale * phase (c && (a i).1 t)) (known ⟨i,.inl t⟩).symm
  · apply Finset.prod_congr rfl; intro w _
    exact congrArg (fun c => scale * scale * phase (c && (a i).2 w)) (known ⟨i,.inr w⟩).symm

open scoped Classical in
/-- Sum the actual middle-with-readout matrix columns with the normalized
initial plus amplitude on every emitted write variable. The remaining
sources have specified input and output bits. -/
theorem plus_matrix (base out : s.fresh.Wire → Bool) :
    let bs := banks s
    let x := raw s (into s base)
    let y := raw s (into s out)
    (∑ a : AllChoices s, scale ^ Fintype.card (Vars s) *
      run (RoundWriteClocks.readTerminal s.chain.banks s.chain.cut)
        (s.freshMiddle 1 s.advance.chain.steps (basis (put s base a))) out) =
      (if ∀ i : Clock bs, Supported (bs.get i) (mixed i.val x y) y then
        ∏ i : Clock bs, phase (Junction.Fourier.graph (bs.get i).rows (mixed i.val x y)) else 0) *
        remainder s base out := by
  classical
  intro bs x y
  rw [← contracted s.chain.cut s.chain.banks x y,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [fresh_read_matrix]
  have norm := normalization s base out a
  rw [mul_left_comm, norm]
  unfold freshDiagonal diagonal
  rw [rawPut,Finset.prod_mul_distrib]
  ring

end
end DepthReduction.Pairing.NamedWriteMatrix

module

public import DepthReduction.BlockPreparation
public import DepthReduction.CutKernel

/-! # Coherent repetition support for all destination slots

The native simultaneous encoder uses one arbitrary finite family of slots.
Signs can depend jointly on every source parity. After the Hadamard boundary,
all slots repeat their source bit and the remaining ket has the unslotted
measurement amplitude, including its normalization.
-/

@[expose] public section

namespace DepthReduction.Pairing.Preparation.SlotSupport
open Circuit Circuit.NativeBank Circuit.SignedCube Slots Junction
variable {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

abbrev word (A : Type) := A → Bool
noncomputable abbrev transform (f : Ket A) := run [uniformLayer] f
def character (x y : word A) := ∏ a, phase (x a && y a)
noncomputable def coefficient (x y : word A) := ∏ a, scale * phase (x a && y a)

private theorem basis_coefficient (x y : word A) : transform (basis x) y = coefficient x y := by
  let tick : CutKernel.Tick A := ⟨[],Finset.univ⟩
  have entry := CutKernel.basis_entry [tick] (by simp [tick,CutKernel.Fresh]) x y
  have layer : tick.step.boundary = uniformLayer := by
    simp [tick,CutKernel.Tick.step,TerminalChain.boundary,uniformLayer]
  have trivialBank : NativeBank.action tick.bank (basis x) = basis x := by
    funext z; simp [NativeBank.action,tick,Bank.eval,phase]
  simpa only [List.map_singleton,TerminalChain.execute,List.foldl_cons,List.foldl_nil,TerminalChain.action,
    layer,show tick.step.bank = tick.bank from rfl,trivialBank,CutKernel.entry,tick,Bank.eval,List.foldr_nil,phase,Bool.false_eq_true,ite_false,
    one_mul,Finset.empty_union,CutKernel.entries,Finset.mem_univ,ite_true,coefficient] using entry

private theorem expansion (f : Ket A) : f = ∑ x, f x • basis x := by
  classical funext y; simp [basis,Finset.sum_apply,mul_ite]

theorem transform_sum (f : Ket A) (y : word A) :
    transform f y = ∑ x, f x * coefficient x y := by
  change run _ f _ = _
  conv_lhs => rw [← linearRun_apply,expansion f,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,linearRun_apply,basis_coefficient]

private theorem orth (a b : Bool) :
    (∑ z : Bool, (scale * phase (a && z)) * (scale * phase (z && b))) =
      if a = b then 1 else 0 := by
  cases a <;> cases b <;> norm_num [phase,scale_sq]

theorem transform_twice (f : Ket A) : transform (transform f) = f := by
  have onBasis (x y : word A) : transform (transform (basis x)) y = basis x y := by
    rw [transform_sum]
    simp only [basis_coefficient,coefficient,← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun a z => (scale * phase (x a && z)) * (scale * phase (z && y a)))]
    simp only [orth,Finset.prod_ite_zero,Finset.prod_const_one,Finset.mem_univ,true_implies]
    by_cases h : y = x
    · simp [h,basis]
    · simp [h,basis,show ¬∀ i, x i = y i from fun he => h (funext he).symm]
  let H : Ket A →ₗ[ℂ] Ket A := linearRun [uniformLayer]
  have h (f : Ket A) : H f = transform f := linearRun_apply ..
  change transform (transform f) = f
  rw [←h,←h,expansion f,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul,map_smul,h,h,show transform (transform (basis x)) = basis x from funext (onBasis x)]

def repeatWord (src : B → A) (x : word A) : word (A ⊕ B) := Sum.elim x (x ∘ src)
abbrev agrees (src : B → A) (w : word (A ⊕ B)) := ∀ b, w (.inr b) = w (.inl (src b))
noncomputable def repeated (src : B → A) (f : Ket A) : Ket (A ⊕ B) :=
  fun w => if agrees src w then f (w ∘ Sum.inl) else 0

omit [DecidableEq B] in
private theorem repeat_expansion (src : B → A) (f : Ket A) :
    repeated src f = ∑ x, f x • basis (repeatWord src x) := by
  classical
  funext w
  have same (x : word A) : w = repeatWord src x ↔ agrees src w ∧ w ∘ Sum.inl = x := by
    constructor
    · rintro rfl; exact ⟨fun _ => rfl,rfl⟩
    · rintro ⟨a,rfl⟩; funext i; cases i with | inl i => rfl | inr b => exact a b
  simp only [repeated,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basis,same]
  by_cases ha : agrees src w
  · rw [ite_eq_left ha]
    simp only [and_iff_right ha,mul_ite,mul_one,mul_zero]
    simp
  · simp [ha]

noncomputable def merge (src : B → A) (w : word (A ⊕ B)) (a : A) : Bool :=
  xor (w (.inl a)) (parity (((Finset.univ.filter (fun b => src b = a)).toList).map (w ∘ Sum.inr)))

private theorem sign_xor (a b c : Bool) : phase (a && xor b c) = phase (a && b) * phase (a && c) := by
  cases a <;> cases b <;> cases c <;> norm_num [phase]

omit [DecidableEq B] [Fintype B] in
private theorem sign_list (s : Finset B) (a : Bool) (v : B → Bool) :
    phase (a && parity (s.toList.map v)) = ∏ b ∈ s, phase (a && v b) := by
  have aux (bs : List B) : phase (a && parity (bs.map v)) = (bs.map fun b => phase (a && v b)).prod := by
    induction bs with
    | nil => simp [Junction.parity,phase]
    | cons b bs ih => exact (sign_xor _ _ _).trans (congrArg (phase (a && v b) * ·) ih)
  rw [aux,Finset.prod_map_toList]

omit [DecidableEq B] in
private theorem repeat_sign (src : B → A) (x : word A) (w : word (A ⊕ B)) :
    character (repeatWord src x) w = character x (merge src w) := by
  simp only [character,Fintype.prod_sum_type,repeatWord,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,merge,sign_xor,
    sign_list,Finset.prod_mul_distrib]
  congr 1
  have group := Finset.prod_fiberwise (Finset.univ : Finset B) src (fun b => phase (x (src b) && w (.inr b)))
  rw [← group]
  apply Finset.prod_congr rfl; intro a _
  apply Finset.prod_congr rfl; intro b hb
  simp [(Finset.mem_filter.mp hb).2]

omit [DecidableEq B] in
private theorem repeat_coefficient (src : B → A) (x : word A) (w : word (A ⊕ B)) :
    coefficient (repeatWord src x) w = scale^(Fintype.card B) * coefficient x (merge src w) := by
  have factor {T : Type} [Fintype T] (u v : word T) : coefficient u v = scale^(Fintype.card T) * character u v := by
    simp [coefficient,character,Finset.prod_mul_distrib]
  rw [factor,factor,repeat_sign,Fintype.card_sum,pow_add]; ring

theorem transform_repeated (src : B → A) (f : Ket A) (w : word (A ⊕ B)) :
    transform (repeated src f) w = scale^(Fintype.card B) * transform f (merge src w) := by
  rw [transform_sum f]
  change run _ _ _ = _
  rw [← linearRun_apply,repeat_expansion,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,linearRun_apply,basis_coefficient,
    repeat_coefficient,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_left_comm ..

/-- Before the cut the amplitude of all encoded slots depends only on the
parity of each source and its entire set of copies. -/
theorem encoded_value (src : B → A) (f : Ket A) (w : word (A ⊕ B)) :
    encoded src f w = scale^(Fintype.card B) * f (merge src w) := by
  change transform (repeated src (transform f)) w = _
  rw [transform_repeated,transform_twice]

/-- After any joint diagonal acting through the slot parities, a single
Hadamard layer on every slot writes exact repetition records for all sources. -/
theorem encoded_cut (src : B → A) (f weight : Ket A) :
    transform (fun w => weight (merge src w) * encoded src f w) =
      repeated src (transform (fun x => weight x * f x)) := by
  have eq : (fun w => weight (merge src w) * encoded src f w) = encoded src (fun x => weight x * f x) := by
    funext w; rw [encoded_value,encoded_value]; ring
  rw [eq]
  exact transform_twice (repeated src (transform (fun x => weight x * f x)))

end DepthReduction.Pairing.Preparation.SlotSupport

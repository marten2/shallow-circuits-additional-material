module

public import DepthReduction.Exact.SelectBinaryAddress
public import DepthReduction.Exact.CompilerWidth

/-! # Clean native SELECT and absolute-depth compression -/

@[expose] public section

namespace DepthReduction.Exact.Select

open Circuit NativeBank SmallRegister CatalyticQFT
open SmallRegister.IntervalSelect (dispatch)
open Paper.Composition (Register)

noncomputable section

def selectLayout (m M : ℕ) (I R : Type) :
    AddressedSlots m M I ⊕ R ≃ (I ⊕ Fin m) ⊕ ((Fin M ⊕ (Fin M × I)) ⊕ R) where
  toFun := Sum.elim
    (Sum.elim (fun a => .inl (.inr a))
      (Sum.elim (Sum.elim (fun j => .inr (.inl (.inl j))) (fun i => .inl (.inl i)))
        (fun x => .inr (.inl (.inr x))))) (fun r => .inr (.inr r))
  invFun := Sum.elim
    (Sum.elim (fun i => .inl (.inr (.inl (.inr i)))) (fun a => .inl (.inl a)))
    (Sum.elim (Sum.elim (fun j => .inl (.inr (.inl (.inl j))))
      (fun x => .inl (.inr (.inr x)))) (fun r => .inr r))
  left_inv := by rintro ((a|((j|i)|p))|r) <;> rfl
  right_inv := by rintro ((i|a)|((j|p)|r)) <;> rfl

private theorem selectLayout_basis {m M : ℕ} {I R : Type} [Fintype I] [Fintype R]
    (j : Fin M) (x : I → Bool) :
    relabel (selectLayout m M I R) (cleanInput (basis (binarySlotWord (m := m) j x))) =
      cleanInput (tensor (basis x) (basis (IntervalFlags.addressWord m j.val))) := by
  rw [clean_tensor,clean_tensor,← tensor_basis,← tensor_basis,← tensor_basis]
  let e := selectLayout m M I R
  let left := Sum.elim (binarySlotWord (m := m) j x) (fun _ : R => false)
  let right := Sum.elim (Sum.elim x (IntervalFlags.addressWord m j.val))
    (fun _ : (Fin M ⊕ Fin M × I) ⊕ R => false)
  have word : left = right ∘ e := by
    funext k
    rcases k with ((a|((j|i)|p))|r) <;> rfl
  rw [show Sum.elim (binarySlotWord (m := m) j x) (fun _ : R => false) = left from rfl,word]
  funext y
  change basis (right ∘ e) (y ∘ e) = basis right y
  by_cases hy : y = right
  · subst y
    simp [basis]
  · have h : y ∘ e ≠ right ∘ e := by
      intro eq
      apply hy
      funext k
      obtain ⟨v,rfl⟩ := e.surjective k
      exact congrFun eq v
    simp [basis,hy,h]

theorem selectLayout_input {m M : ℕ} {I R : Type} [Fintype I] [DecidableEq I] [Fintype R]
    (j : Fin M) (ψ : Ket I) :
    relabel (selectLayout m M I R) (cleanInput (binarySlotKet j ψ)) =
      cleanInput (tensor ψ (basis (IntervalFlags.addressWord m j.val))) := by
  have exp : ψ = ∑ x : I → Bool, ψ x • basis x := by
    funext x
    simp [basis,Finset.sum_ite_eq]
  have sum : relabel (selectLayout m M I R) (cleanInput (binarySlotKet j ψ)) =
      ∑ x : I → Bool, ψ x • relabel (selectLayout m M I R) (cleanInput (basis (binarySlotWord j x))) := by
    funext y
    unfold binarySlotKet relabel cleanInput
    simp [smul_eq_mul]
  rw [sum]
  simp_rw [selectLayout_basis]
  funext y
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h : ∀ i : (Fin M ⊕ Fin M × I) ⊕ R, y (.inr i) = false
  · simp only [cleanInput,ite_eq_left h,tensor]
    let v := (y ∘ Sum.inl) ∘ Sum.inl
    let b := basis (IntervalFlags.addressWord m j.val) ((y ∘ Sum.inl) ∘ Sum.inr)
    have amplitudes : (∑ x : I → Bool, ψ x * basis x v) = ψ v := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using (congrFun exp v).symm
    calc
      _ = (∑ x : I → Bool, ψ x * basis x v) * b := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun x _ => (mul_assoc _ _ _).symm)
      _ = _ := by rw [amplitudes]
  · simp only [cleanInput,ite_eq_right h,mul_zero,Finset.sum_const_zero]

theorem dispatch_tensor_basis {m : ℕ} {I : Type}
    (U : (Fin m → Bool) → Ket I →ₗ[ℂ] Ket I) (a : Fin m → Bool) (ψ : Ket I) :
    dispatch U (tensor ψ (basis a)) = tensor (U a ψ) (basis a) := by
  funext y
  have slice : Spectator.slice (tensor ψ (basis a)) (y ∘ Sum.inr) = basis a (y ∘ Sum.inr) • ψ := by
    funext v
    simp [Spectator.slice,tensor,Pi.smul_apply,smul_eq_mul,mul_comm]
  unfold dispatch
  rw [slice,map_smul]
  by_cases h : y ∘ Sum.inr = a
  · simp [tensor,h,basis]
  · simp [tensor,h,basis]

/-- Exact native SELECT with all address flag and slot wires hidden in
zeroed work. The physical branch depth enters linearly. -/
theorem native_select_ct_clean :
    ∃ (K D C B A X E : ℕ), ∀ {I : Type} [Fintype I] [DecidableEq I]
      (m : ℕ) (p : Fin (2^m) → Program I) (d : ℕ), (∀ j, depth (p j) ≤ d) →
      ∃ (R : Register) (q : Program ((I ⊕ Fin m) ⊕ R.Wire)),
        depth q ≤ K*d+D ∧ Fintype.card R.Wire ≤
          2^m+(2^m)*Fintype.card I + 2*(B*((2^m)*Fintype.card I)) +
          ((Finset.univ.toList.map fun j => ((p j).map fun l => l.gates.length).sum).sum) * (Fintype.card I*C+2) +
          2*(2*m+2*m*A+((2^m)*(2*(m+1)))*(X*(m+6)^E)) ∧
        ∀ ψ, run q (cleanInput ψ) = cleanInput
          (dispatch (fun a => linearRun (p (IntervalFlags.addressEquiv m a))) ψ) := by
  obtain ⟨C,K,B,A,X,E,H⟩ := native_select_binary_slots
  refine ⟨K,10*(70*Manuscript.depthBound+246)+2*(2*manySumDepth+70*Manuscript.depthBound+246),
    C,B,A,X,E,fun {I} _ _ m p d hd => ?_⟩
  let M := 2^m
  obtain ⟨R,r,dr,wr,hr⟩ := H m M p d hd
  let e := selectLayout m M I R.Wire
  let Q : Register := ⟨(Fin M ⊕ (Fin M × I)) ⊕ R.Wire,inferInstance,inferInstance⟩
  let q := r.map (Layer.rename e.toEmbedding)
  refine ⟨Q,q,?_,?_,fun ψ => ?_⟩
  · exact (List.length_map _).le.trans (dr.trans_eq (by ring))
  · change Fintype.card ((Fin M ⊕ Fin M × I) ⊕ R.Wire) ≤ _
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact Nat.add_le_add_left wr _ |>.trans_eq (by dsimp only [M]; ring)
  let U (a : Fin m → Bool) := linearRun (p (IntervalFlags.addressEquiv m a))
  have per (a : Fin m → Bool) (ξ : Ket I) :
      run q (cleanInput (tensor ξ (basis a))) = cleanInput (tensor (U a ξ) (basis a)) := by
    let j := IntervalFlags.addressEquiv m a
    have value : IntervalFlags.addressWord m j.val = a := IntervalFlags.addressWord_value m a
    rw [show U a ξ = run (p j) ξ from linearRun_apply _ _]
    rw [← value,← selectLayout_input (R := R.Wire)]
    rw [show q = _ from rfl,rename_run,hr j j.isLt ξ,selectLayout_input]
  let parts (a : Fin m → Bool) := tensor (Spectator.slice ψ a) (basis a)
  have exp : ψ = ∑ a : Fin m → Bool, parts a := by
    funext x
    simp [parts,tensor,Spectator.slice,basis]
  have cleanSums (f : (Fin m → Bool) → Ket (I ⊕ Fin m)) :
      cleanInput (A := Q.Wire) (∑ a, f a) = ∑ a, cleanInput (f a) := by
    funext x
    by_cases h : ∀ i : Q.Wire, x (.inr i) = false <;> simp [cleanInput,h]
  change run q (cleanInput ψ) = cleanInput (dispatch U ψ)
  have dispatchSum : dispatch U ψ = ∑ a : Fin m → Bool, dispatch U (parts a) := by
    funext x
    unfold dispatch
    have sl : Spectator.slice ψ (x ∘ Sum.inr) = ∑ a : Fin m → Bool, Spectator.slice (parts a) (x ∘ Sum.inr) := by
      conv_lhs => rw [exp]
      funext y
      simp [Spectator.slice,Finset.sum_apply]
    rw [sl,map_sum]
    simp only [Finset.sum_apply]
  rw [dispatchSum,cleanSums,exp,cleanSums,← linearRun_apply,map_sum]
  simp only [linearRun_apply,parts,per,dispatch_tensor_basis]

open ShorModExp in
/-- At fixed branch depth, compact the entire physical SELECT at once.
The output phase is common to all addresses. Width is polynomial in
logical width plus branch count, and fanout expansion uses at most 144
T clocks and logarithmic total depth. -/
theorem exact_select_ct_144 (d : ℕ) :
    ∃ L C E : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
      (m : ℕ) (p : Fin (2^m) → Program I), (∀ j, depth (p j) ≤ d) →
      ∃ (R : Register) (q u : Program ((I ⊕ Fin m) ⊕ R.Wire)),
        depth q ≤ 144 ∧ Clean q (dispatch (fun a => linearRun (p (IntervalFlags.addressEquiv m a)))) ∧
        FanoutExpansion.OrdinaryProgram u ∧ FanoutExpansion.tClocks u ≤ 144 ∧
        depth u ≤ L*Nat.clog 2 (Fintype.card I+m+2^m+4) ∧
        Clean u (dispatch (fun a => linearRun (p (IntervalFlags.addressEquiv m a)))) ∧
        Fintype.card ((I ⊕ Fin m) ⊕ R.Wire) ≤ C*(Fintype.card I+m+2^m+4)^E := by
  obtain ⟨K,D,B,C',A,X,F,build⟩ := native_select_ct_clean
  let compiler := Manuscript.DepthCompiler.direct144
  let w (s : ℕ) := s+s+s*s+2*(C'*(s*s))+(s*d*s)*(s*B+2)+
    2*(2*s+2*s*A+(s*(2*(s+1)))*(X*(s+6)^F))
  have poly : AbsoluteCollapse.PolynomialWidth w := by unfold w; crt_poly
  obtain ⟨C,E,cap⟩ := (native_spread_width_polynomial compiler (K*d+D)).comp poly
  refine ⟨144*(2*(Nat.clog 2 C+E)+1),C,E,fun {I} _ _ m p hp => ?_⟩
  obtain ⟨R,r,dr,wr,act⟩ := build m p d hp
  let n := Fintype.card I
  let M := 2^m
  let s := n+m+M
  have sites : ((Finset.univ.toList.map fun j => ((p j).map fun l => l.gates.length).sum).sum) ≤ M*d*n := by
    rw [Finset.sum_map_toList]
    calc
      _ ≤ ∑ _ : Fin M, d*n := Finset.sum_le_sum (fun j _ =>
        (native_gate_count_le_depth_width (p j)).trans (Nat.mul_le_mul_right _ (hp j)))
      _ = _ := by simp [M,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc]
  have size : Fintype.card ((I ⊕ Fin m) ⊕ R.Wire) ≤ w s := by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
    apply (Nat.add_le_add_left wr _).trans
    unfold w
    rw [← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
    have nn : n ≤ s := (Nat.le_add_right n m).trans (Nat.le_add_right _ M)
    have mm : m ≤ s := (Nat.le_add_left m n).trans (Nat.le_add_right _ M)
    have MM : M ≤ s := Nat.le_add_left M _
    have total : n+m ≤ s := Nat.le_add_right _ M
    gcongr
    exact sites.trans (by gcongr)
  obtain ⟨T,q,⟨z,hz,h⟩,dq,wq⟩ := CompilerCompression.native compiler R r _ (w s) (K*d+D) size dr act
  have width := wq.trans (cap s)
  obtain ⟨u,ord,t,du,eq⟩ := logarithmic_expansion q 144 C E s dq width
  exact ⟨T,q,u,dq,⟨z,hz,h⟩,ord,t,du,⟨z,hz,fun ψ => (eq _).trans (h ψ)⟩,width⟩

/-- Add identity arms at unused binary addresses. -/
def padBranches {M : ℕ} {I : Type} [DecidableEq I] (p : Fin M → Program I)
    (j : Fin (2^(Nat.clog 2 M))) : Program I :=
  if h : j.val < M then p ⟨j.val,h⟩ else []

open ShorModExp in
/-- The fixed-depth branch compiler works for any positive branch count.
The padded count and binary address length enter only through a polynomial
in the original branch count plus data width. -/
theorem exact_select_ct_144_padded (d : ℕ) :
    ∃ L C E : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
      {M : ℕ} (p : Fin M → Program I), 0 < M → (∀ j, depth (p j) ≤ d) →
      let m := Nat.clog 2 M
      let U (a : Fin m → Bool) := linearRun (padBranches p (IntervalFlags.addressEquiv m a))
      ∃ (R : Register) (q u : Program ((I ⊕ Fin m) ⊕ R.Wire)),
        depth q ≤ 144 ∧ Clean q (dispatch U) ∧
        FanoutExpansion.OrdinaryProgram u ∧ FanoutExpansion.tClocks u ≤ 144 ∧
        depth u ≤ L*Nat.clog 2 (Fintype.card I+M+4) ∧ Clean u (dispatch U) ∧
        Fintype.card ((I ⊕ Fin m) ⊕ R.Wire) ≤ C*(Fintype.card I+M+4)^E := by
  obtain ⟨_,A,E,build⟩ := exact_select_ct_144 d
  let C := A*3^E
  refine ⟨144*(2*(Nat.clog 2 C+E)+1),C,E,fun {I} _ _ {M} p pos hp => ?_⟩
  let m := Nat.clog 2 M
  let n := Fintype.card I
  have dep (j : Fin (2^m)) : depth (padBranches p j) ≤ d := by
    unfold padBranches
    split
    · exact hp _
    · exact Nat.zero_le _
  obtain ⟨R,q,_,dq,⟨z,hz,act⟩,_,_,_,_,wq⟩ := build m (padBranches p) dep
  have mc : m ≤ M := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := M)).le
  have padding : 2^m ≤ 2*M := by
    by_cases h : M ≤ 1
    · rw [show m = 0 from Nat.clog_of_right_le_one h 2]
      simp only [pow_zero]
      omega
    · have mp : 0 < m := Nat.clog_pos (by decide) (by omega)
      calc
        2^m = 2^(m-1)*2 := by rw [← pow_succ, show m-1+1 = m by omega]
        _ ≤ M*2 := Nat.mul_le_mul_right _ (Nat.pow_pred_clog_lt_self 2 (by omega : 1 < M)).le
        _ = 2*M := Nat.mul_comm _ _
  have width : Fintype.card ((I ⊕ Fin m) ⊕ R.Wire) ≤ C*(n+M+4)^E := by
    refine wq.trans ?_
    calc
      _ ≤ A*(3*(n+M+4))^E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [mul_pow,Nat.mul_assoc]
  obtain ⟨u,ord,t,du,eq⟩ := logarithmic_expansion q 144 C E (n+M) dq width
  exact ⟨R,q,u,dq,⟨z,hz,act⟩,ord,t,du,⟨z,hz,fun ψ => (eq _).trans (act ψ)⟩,width⟩

/-- Exact LCU for native branches and a supplied native preparation.
The address is projected only in the block identity, and the branch
compiler's private workspace is already clean. -/
theorem native_lcu_ct_clean : ∃ K D : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I]
    {m : ℕ} (prepare : Program (Fin m)) (p : Fin (2^m) → Program I) (d : ℕ),
    (∀ j, depth (p j) ≤ d) →
    ∃ (R : Register) (q : Program (I ⊕ (Fin m ⊕ R.Wire))),
      depth q ≤ K*d+D+5*depth prepare ∧
      let χ := run prepare (basis fun _ => false)
      ∀ ψ, FreshBlocks.block (run q) ψ =
        ∑ a : Fin m → Bool, (star (χ a)*χ a) • run (p (IntervalFlags.addressEquiv m a)) ψ := by
  obtain ⟨K,D,_,_,_,_,_,build⟩ := native_select_ct_clean
  refine ⟨K,D,fun {I} _ _ {m} prepare p d dp => ?_⟩
  obtain ⟨R,s,ds,_,act⟩ := build m p d dp
  obtain ⟨dep,h⟩ := exact_lcu_block prepare s (fun a => linearRun (p (IntervalFlags.addressEquiv m a))) act
  exact ⟨R,lcuProgram prepare s,dep ▸ Nat.add_le_add_right ds _,fun ψ => by simpa only [linearRun_apply] using h ψ⟩

end
end DepthReduction.Exact.Select

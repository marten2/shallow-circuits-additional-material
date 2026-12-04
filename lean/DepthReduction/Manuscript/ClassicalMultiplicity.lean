module

public import DepthReduction.Manuscript.ClassicalBounds
public import DepthReduction.Manuscript.PathBudget

/-! # A path-sensitive clean oracle for log-depth Boolean circuits -/

@[expose] public section

namespace DepthReduction.Manuscript.Classical

open Circuit WeightedRetime
open Paper.Composition (Register)
open scoped Nat

noncomputable section

private theorem ordinary_arity {W : Type} [DecidableEq W] (p : Program W)
    (o : Exact.FanoutExpansion.OrdinaryProgram p) :
    ∀ l ∈ p, ∀ g ∈ l.gates, g.support.card ≤ 2 := by
  intro l hl g hg
  have ok := o l hl g hg
  cases g <;> simp_all [Exact.FanoutExpansion.IsOrdinary,Gate.support]

/-- The original input bank can be counted in the logarithmic threshold
by adjoining idle wires to the forest. The physical path certificate
survives this placement and applies before the exterior copies. -/
theorem padded_forest_path {I O : Type} [Fintype O] [DecidableEq O] {d : ℕ}
    (f : O → Tree I d) (T N : ℕ) (fit : ∀ o, (f o).andDepth ≤ T) :
    let L := (Σ _ : O, Leaves d) ⊕ O
    let R : Register := ⟨ForestScratch O d ⊕ Fin N,inferInstance,inferInstance⟩
    ∃ p : Program (L ⊕ R.Wire), depth p ≤ 215*d+5 ∧ Exact.FanoutExpansion.OrdinaryProgram p ∧
      PathBudget.Bound p (fun _ => 0) (fun _ => 86*T) ∧
      Fintype.card (L ⊕ R.Wire) = Fintype.card O*(2*2^d)+N ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (ψ ∘ xorWrite (forestValue f)) := by
  intro L R
  obtain ⟨p,d₀,ord,bnd,pa⟩ := forest_oracle_path f T fit
  let A := ForestScratch O d
  let e := Equiv.sumAssoc L A (Fin N)
  let z := ([] : Program (Fin N))
  let q := (parallel p z).map (Layer.rename e.toEmbedding)
  refine ⟨q,?_,?_,?_,?_,fun ψ => ?_⟩
  · change depth q ≤ _
    rw [show depth q = depth (parallel p z) from List.length_map _,parallel_depth]
    exact max_le d₀ (Nat.zero_le _)
  · exact Exact.FanoutExpansion.ordinary_rename _ (Exact.FanoutExpansion.ordinary_parallel _ _ ord
      (by simp [z,Exact.FanoutExpansion.OrdinaryProgram]))
  · have b : PathBudget.Bound z (fun _ => 0) (fun _ => 0) := .nil (fun _ => le_rfl)
    exact PathBudget.rename e (by simpa only [max_zero] using PathBudget.parallel_uniform bnd b)
  · have h := forest_width O d
    change Fintype.card (L ⊕ (A ⊕ Fin N)) = _
    rw [← Fintype.card_congr e,Fintype.card_sum,Fintype.card_fin]
    exact congrArg (·+N) h
  · change run q (cleanInput ψ) = _
    rw [← nested_input (A := A) (B := Fin N) ψ,show q = _ from rfl,rename_run,clean_tensor (A := Fin N),
      parallel_run,run_nil,pa,← clean_tensor,nested_input]

private theorem log_mono {n m : ℕ} (h : n ≤ m) (hn : 0 < n) : n.log2 ≤ m.log2 :=
  (Nat.le_log2 (ne_of_gt (hn.trans_le h))).2 ((Nat.log2_self_le (ne_of_gt hn)).trans h)

private theorem size_pow {n d K : ℕ} (hn : 0 < n) (h : d ≤ K*n.log2) : 2^d ≤ n^K := by
  refine (Nat.pow_le_pow_right (by decide) h).trans ?_
  rw [Nat.mul_comm K,pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_self_le (ne_of_gt hn)) _

/-- Corollary 4.3 on the unrolled forest. Explicit shared-input copies
cost two fanout clocks. The reversible forest has at most `86*T`
native T gates on an overlap path through compute and uncompute. -/
theorem multiplicative_forest_oracle (K : ℕ) :
    ∃ C E : ℕ, ∀ {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
      {d : ℕ} (f : O → Tree I d) (T : ℕ),
      let N := Fintype.card I + Fintype.card O + 2
      d ≤ K*N.log2 → (∀ o, (f o).andDepth ≤ T) →
      ∃ (A : Register) (q : Program ((I ⊕ O) ⊕ A.Wire)),
        Clean q (· ∘ xorWrite (evalTrees f)) ∧
        depth q ≤ 2+144*(2+(64*(215*K+6)*86*(T+1)).sqrt) ∧
        Fintype.card ((I ⊕ O) ⊕ A.Wire) ≤ C*N^E := by
  let C₀ := DepthCompiler.direct144
  let P := C₀.widthFactor * 2^8
  let F := 16+8*C₀.spreadExponent
  refine ⟨1+P*5^F,(K+1)*F+1,fun {I O} _ _ _ _ {d} f T small fit => ?_⟩
  classical
  let N := Fintype.card I+Fintype.card O+2
  let L := Σ _ : O, Leaves d
  let R : Register := ⟨ForestScratch O d ⊕ Fin N,inferInstance,inferInstance⟩
  let W := (L ⊕ O) ⊕ R.Wire
  let M := Fintype.card W
  let S := 64*(215*K+6)*86*(T+1)
  obtain ⟨p,dp,op,bp,pw,pa⟩ := padded_forest_path f T N fit
  let D := depth p
  let t := min (86*T) D
  let chunk := max 1 (((M+2).log2 / (bucketSize D t+2)).sqrt)
  let blocks := (2*t+1) ⌈/⌉ chunk
  have NN : 2 ≤ N := by dsimp [N]; omega
  have logpos : 1 ≤ N.log2 := (Nat.le_log2 (by omega)).2 (by omega)
  have MN : N ≤ M := by
    change M = _ at pw
    omega
  have mono : N.log2 ≤ (M+2).log2 := log_mono (by omega) (by omega)
  have logp : 0 < (M+2).log2 := by omega
  have dlog : D+1 ≤ (215*K+6)*N.log2 := by
    have hp : 215*d ≤ 215*(K*N.log2) := Nat.mul_le_mul_left _ small
    have h6 : 6 ≤ 6*N.log2 := by omega
    simp only [Nat.add_mul,Nat.mul_assoc]
    dsimp only [D]
    omega
  have tlog : t+1 ≤ 86*(T+1) := by
    have ht : t ≤ 86*T := min_le_left ..
    omega
  have sq : (blocks-1)^2 ≤ S := by
    have bb : (blocks-1)^2*(M+2).log2 ≤ 64*(D+1)*(t+1) :=
      (serial_bucket_count M D t (min_le_right ..)).2
    have h := bb.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 64 dlog) tlog)
    have arrange : 64*((215*K+6)*N.log2)*(86*(T+1)) = S*N.log2 := by dsimp [S]; ring
    rw [arrange] at h
    exact Nat.le_of_mul_le_mul_right (h.trans (Nat.mul_le_mul_left S mono)) logp
  have blockDepth : (blocks+1)*C₀.hStar ≤ 144*(2+S.sqrt) := by
    have bs : blocks-1 ≤ S.sqrt := (Nat.le_sqrt).mpr (by simpa only [pow_two] using sq)
    change (blocks+1)*144 ≤ _
    omega
  obtain ⟨B,q,qc,qd,qw⟩ := Exact.CleanCompression.compress_via (hStar := (blocks+1)*C₀.hStar) R p
    (· ∘ xorWrite (forestValue f)) (P*(M+2)^F) pa (fun e => by
      let v := p.map (Layer.rename e.toEmbedding)
      have vd : depth v = D := List.length_map _
      have vb := PathBudget.rename e bp
      have vo := Exact.FanoutExpansion.ordinary_rename e.toEmbedding op
      have budget (i : ℕ) (hi : i < (v.flatMap Layer.gates).length) (xs : List ℕ)
          (hp : Path (overlapEdge (v.flatMap Layer.gates)) i xs) :
          xs.countP (tAt (v.flatMap Layer.gates)) ≤ t := by
        refine Nat.le_min.mpr ⟨PathBudget.paths vb i hi xs hp,?_⟩
        exact List.countP_le_length.trans ((path_length_le_depth v hi hp).trans_eq vd)
      have out := native_retimed_serial C₀ v t (ordinary_arity v vo) budget
      simpa only [v,D,M,W,L,blocks,chunk,P,F,depth,List.length_map] using out)
  obtain ⟨z,hz,exactQ⟩ := qc
  let src : L → I := leafSources f
  let copy := [Scatter.layer (some ∘ src)]
  have read (ψ : Ket (I ⊕ L)) : run copy ψ = ψ ∘ Scatter.copyWord (some ∘ src) :=
    (run_singleton _ _).trans (funext (Scatter.layer_act _ _))
  obtain ⟨r,rd,_,ra⟩ := connect_inputs src copy q (forestValue f) z read exactQ
  let A : Register := ⟨L ⊕ B.Wire,inferInstance,inferInstance⟩
  refine ⟨A,r,⟨z,hz,ra⟩,?_,?_⟩
  · rw [rd,show depth copy = 1 from rfl]
    exact Nat.add_le_add_left (qd.trans blockDepth) _
  · have Nd : 2^d ≤ N^K := size_pow (by omega) small
    have nle : Fintype.card I ≤ N := by dsimp [N]; omega
    have mle : Fintype.card O ≤ N := by dsimp [N]; omega
    have Npow : N ≤ N^(K+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < N) (by omega : 1 ≤ K+1)
    have fwidth : Fintype.card O*(2*2^d) ≤ 2*N^(K+1) :=
      (Nat.mul_le_mul mle (Nat.mul_le_mul_left 2 Nd)).trans_eq (by rw [pow_succ]; ring)
    have mpow : M+2 ≤ 5*N^(K+1) := by
      change M = _ at pw
      omega
    have envelope : P*(M+2)^F ≤ P*5^F*N^((K+1)*F) := by
      calc
        _ ≤ P*(5*N^(K+1))^F := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mpow _)
        _ = _ := by rw [mul_pow,← pow_mul]; ring
    change Fintype.card ((I ⊕ O) ⊕ (L ⊕ B.Wire)) ≤ _
    simp only [Fintype.card_sum] at qw ⊢
    have first : Fintype.card I + (Fintype.card L+Fintype.card O+Fintype.card B.Wire) ≤
        N+P*5^F*N^((K+1)*F) := Nat.add_le_add nle (qw.trans envelope)
    have increase : N^((K+1)*F) ≤ N^((K+1)*F+1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have nup : N ≤ N^((K+1)*F+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < N) (by omega : 1 ≤ (K+1)*F+1)
    calc
      _ = Fintype.card I + (Fintype.card L+Fintype.card O+Fintype.card B.Wire) := by ac_rfl
      _ ≤ _ := first
      _ ≤ N^((K+1)*F+1)+P*5^F*N^((K+1)*F+1) :=
        Nat.add_le_add nup (Nat.mul_le_mul_left _ increase)
      _ = _ := by ring

/-- The maximum number of nonlinear sites on a path in the padded
Boolean network with gates pointing to their two stored predecessors. -/
def networkMultiplicity {I : Type} : List (BinaryLayer I) → I → ℕ
  | [], _ => 0
  | l::ls, i => max (networkMultiplicity ls (l.left i)) (networkMultiplicity ls (l.right i)) +
    (if nonlinear (l.table i) then 1 else 0)

theorem unroll_multiplicity {I : Type} (ls : List (BinaryLayer I)) (i : I) :
    (unroll ls i).andDepth = networkMultiplicity ls i := by
  induction ls generalizing i with
  | nil => rfl
  | cons l ls ih => simp [unroll,Tree.andDepth,networkMultiplicity,ih]

/-- Clean XOR readout for a logarithmic-depth padded Boolean circuit,
with a polynomial width bound and depth proportional to the square
root of its multiplicative-depth budget. -/
theorem nc_multiplicative_144 (K : ℕ) :
    ∃ C E : ℕ, ∀ {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
      (ls : List (BinaryLayer I)) (output : O → I) (T : ℕ),
      let N := Fintype.card I+Fintype.card O+2
      ls.length ≤ K*N.log2 → (∀ o, networkMultiplicity ls (output o) ≤ T) →
      ∃ (A : Register) (p : Program ((I ⊕ O) ⊕ A.Wire)),
        Clean p (· ∘ xorWrite (networkOutput ls output)) ∧
        depth p ≤ 2+144*(2+(64*(215*K+6)*86*(T+1)).sqrt) ∧
        Fintype.card ((I ⊕ O) ⊕ A.Wire) ≤ C*N^E := by
  obtain ⟨C,E,H⟩ := multiplicative_forest_oracle K
  refine ⟨C,E,fun ls output T dep paths => ?_⟩
  obtain ⟨R,p,pc,pd,pw⟩ := H (unroll ls ∘ output) T dep (fun o => by
    simpa only [Function.comp_apply,unroll_multiplicity] using paths o)
  rw [funext (unroll_exact ls output)] at pc
  exact ⟨R,p,pc,pd,pw⟩

/-- Padded input wires may start at zero and be returned as workspace.
The underlying evaluator preserves those wires on all basis values. -/
theorem nc_multiplicative_padded_inputs_144 (K : ℕ) :
    ∃ C E : ℕ, ∀ {I O X : Type} [Fintype I] [Fintype O] [Fintype X]
      [DecidableEq I] [DecidableEq O] [DecidableEq X]
      (ls : List (BinaryLayer (I ⊕ X))) (output : O → I ⊕ X) (T : ℕ),
      let N := Fintype.card I+Fintype.card X+Fintype.card O+2
      ls.length ≤ K*N.log2 → (∀ o, networkMultiplicity ls (output o) ≤ T) →
      ∃ (A : Register) (p : Program ((I ⊕ O) ⊕ A.Wire)),
        Clean p (· ∘ xorWrite (fun x => networkOutput ls output (Sum.elim x (fun _ => false)))) ∧
        depth p ≤ 2+144*(2+(64*(215*K+6)*86*(T+1)).sqrt) ∧
        Fintype.card ((I ⊕ O) ⊕ A.Wire) ≤ C*N^E := by
  obtain ⟨C,E,H⟩ := nc_multiplicative_144 K
  refine ⟨C,E,fun {I O X} _ _ _ _ _ _ ls output T small paths => ?_⟩
  obtain ⟨R,p,⟨z,hz,pc⟩,pd,pw⟩ := H ls output T (by simpa [Fintype.card_sum] using small) paths
  let e₀ := (Equiv.sumAssoc I X O).trans <|
    (Equiv.sumCongr (Equiv.refl I) (Equiv.sumComm X O)).trans (Equiv.sumAssoc I O X).symm
  let e := (Equiv.sumCongr e₀ (Equiv.refl R.Wire)).trans (Equiv.sumAssoc (I ⊕ O) X R.Wire)
  let A : Register := ⟨X ⊕ R.Wire,inferInstance,inferInstance⟩
  let v := p.map (Layer.rename e.toEmbedding)
  refine ⟨A,v,⟨z,hz,fun ψ => ?_⟩,(List.length_map _).le.trans pd,?_⟩
  · let χ := relabel e₀.symm (cleanInput (A := X) ψ)
    have ident (η : Ket (((I ⊕ X) ⊕ O))) :
        relabel e (cleanInput (A := R.Wire) η) =
          relabel (Equiv.sumAssoc (I ⊕ O) X R.Wire) (cleanInput (A := R.Wire) (relabel e₀ η)) := rfl
    have back : relabel e₀ χ = cleanInput (A := X) ψ := by
      funext x
      simp [χ,relabel,Function.comp_def]
    have init : relabel e (cleanInput (A := R.Wire) χ) = cleanInput (A := X ⊕ R.Wire) ψ := by
      rw [ident,back,nested_input]
    rw [show v = _ from rfl,← init,rename_run,pc]
    change z • relabel e (cleanInput (χ ∘ xorWrite (networkOutput ls output))) = _
    have action : relabel e₀ (χ ∘ xorWrite (networkOutput ls output)) =
        cleanInput (A := X) (ψ ∘ xorWrite (fun x => networkOutput ls output (Sum.elim x (fun _ => false)))) := by
      funext y
      let x := fun i : I => y (.inl (.inl i))
      let u := y ∘ Sum.inr
      let a := fun o : O => xor (y (.inl (.inr o))) (networkOutput ls output (Sum.elim x u) o)
      have chart : xorWrite (networkOutput ls output) (y ∘ e₀) ∘ e₀.symm =
          Sum.elim (Sum.elim x a) u := by
        funext j
        rcases j with (i|o)|i
        · rfl
        · have xeq : (y ∘ e₀) ∘ Sum.inl = Sum.elim x u := by
            funext j
            cases j <;> rfl
          change (xor (y (.inl (.inr o))) (networkOutput ls output ((y ∘ e₀) ∘ Sum.inl) o)) = a o
          rw [xeq]
        · rfl
      change cleanInput ψ (xorWrite (networkOutput ls output) (y ∘ e₀) ∘ e₀.symm) = _
      rw [chart]
      change (if ∀ i : X, u i = false then ψ (Sum.elim x a) else 0) =
        if ∀ i : X, u i = false then
          ψ (xorWrite (fun x => networkOutput ls output (Sum.elim x (fun _ => false)))
            (y ∘ Sum.inl)) else 0
      by_cases h : ∀ i : X, u i = false
      · have zero : u = fun _ => false := funext h
        rw [ite_eq_left h,ite_eq_left h]
        apply congrArg ψ
        funext j
        rcases j with i|o
        · rfl
        · change a o = xor _ (networkOutput ls output (Sum.elim x (fun _ => false)) o)
          simp only [a,zero]
          rfl
      · rw [ite_eq_right h,ite_eq_right h]
    rw [ident,action,nested_input]
  · change Fintype.card ((I ⊕ O) ⊕ (X ⊕ R.Wire)) ≤ _
    rw [← Fintype.card_congr e]
    simpa [Fintype.card_sum] using pw

end
end DepthReduction.Manuscript.Classical

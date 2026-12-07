module

public import DepthReduction.Uniform.ShorCountBaseEmit
public import DepthReduction.Uniform.ShorCountBankLayout
public import DepthReduction.Uniform.ShorCountTerminalLevel
public import DepthReduction.Uniform.ShorRadixBoundedColumn

/-! # Emit all terminal child resources on the numbered count bank

At the last active radix level every child lies in the fixed base range.
The decoder below emits one circuit for the simultaneous preparations at
all sum-tree nodes, in the same blocks as the general recursive bank.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorCountTerminalBank

open Circuit NativeBank CircuitCode Exact ShorCountScale ShorCountSites
open ShorCountBankLayout ShorCountBaseEmit ShorCountFixedWidth ShorCountTerminalLevel
open ShorRadixBoundedColumn (selectBounded selectBounded_output)

abbrev Slot (b h : ℕ) := Fin (SumTree.nodes (2^b) h) × RadixColumn.Site b

/-- The order on the preparation bank is exactly the order used to
place the corresponding state in the parent's online circuit. -/
def chart (b h W : ℕ) : (Σ _ : Slot b h, Fin W) ≃ Fin (bankWidth b h W) :=
  (Equiv.sigmaEquivProd (Slot b h) (Fin W)).trans
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (nodeChart (2^b) h).symm (Equiv.refl _)).trans (bankChart b h W)))

theorem chart_val (b h W : ℕ) (i : Slot b h) (j : Fin W) :
    (chart b h W ⟨i,j⟩).val = (childSites b*W)*i.1.val +
      (W*((2*b)*i.2.1.val+i.2.2.val)+j.val) := by
  change (bankChart b h W ((nodeChart (2^b) h).symm i.1,i.2,j)).val = _
  rw [bankChart_val, Equiv.apply_symm_apply]

private theorem fits (b : ℕ) (i : RadixColumn.Site b) :
    2^(i.2.val+1) ≤ (2^b)^2 := by
  have j := i.2.isLt
  change i.2.val < Nat.clog 2 (RadixColumn.Size b+1) at j
  have bound : i.2.val < 2*b := j.trans_le (Exact.SumCosetPrep.child_probe_width b).le
  rw [← pow_mul, Nat.mul_comm b 2]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

abbrev scale (b : ℕ) := (2^b)^2
abbrev workWidth (K b : ℕ) := scale b ^ K

/-- A flat local state with the data wires first and all private work zero. -/
noncomputable def target (K b : ℕ) (i : RadixColumn.Site b) :
    Ket (Fin (baseWidth (scale b) (RadixColumn.Size b) i.2.val K)) :=
  relabel (baseLayout (scale b) (RadixColumn.Size b) i.2.val K)
    (cleanInput (SumCoset.signed (RadixColumn.Size b+1) i.2.val))

theorem baseWidth_eq (K b : ℕ) (i : RadixColumn.Site b)
    (hasRoom : (RadixColumn.Size b+1)*(i.2.val+1) ≤ workWidth K b) :
    baseWidth (scale b) (RadixColumn.Size b) i.2.val K = workWidth K b := by
  unfold baseWidth
  exact Nat.add_sub_of_le hasRoom

theorem hasRoom (K b : ℕ) (two : 2 ≤ K) (i : RadixColumn.Site b) :
    (RadixColumn.Size b+1)*(i.2.val+1) ≤ workWidth K b := by
  have le : i.2.val+1 ≤ scale b := (Nat.lt_two_pow_self (n := i.2.val+1)).le.trans (fits b i)
  calc
    (RadixColumn.Size b+1)*(i.2.val+1) ≤ scale b * scale b :=
      Nat.mul_le_mul (countRows b).le le
    _ = scale b ^ 2 := (pow_two _).symm
    _ ≤ workWidth K b := Nat.pow_le_pow_right (by positivity) two

/-- The local word includes zero private preparation work at its actual
position in its uniformly padded child block. -/
noncomputable def paddedTarget (K b : ℕ) (two : 2 ≤ K) (i : RadixColumn.Site b) :
    Ket (Fin (workWidth K b)) :=
  relabel (finCongr (baseWidth_eq K b i (hasRoom K b two i))) (target K b i)

private theorem localPrepared (K b : ℕ) (two : 2 ≤ K) (i : RadixColumn.Site b)
    (prepared : FixedPrepared (RadixColumn.Size b) i.2.val (workWidth K b)) :
    ∃ (p : Program (Fin (workWidth K b))) (z : ℂ),
      depth p ≤ Manuscript.depthBound ∧ ‖z‖ = 1 ∧
      run p (basis (fun _ => false)) = z • paddedTarget K b two i := by
  obtain ⟨p,dp,z,hz,hp⟩ := prepared
  let e := (baseLayout (scale b) (RadixColumn.Size b) i.2.val K).trans
    (finCongr (baseWidth_eq K b i (hasRoom K b two i)))
  refine ⟨p.map (Layer.rename e.toEmbedding),z,?_,hz,?_⟩
  · simpa only [depth,List.length_map] using dp
  · rw [← Exact.ParallelKetFamilies.relabel_zero_basis e,rename_run,hp]
    rfl

private theorem zero_product (W b h : ℕ) :
    ParallelKetFamilies.productKet (V := fun _ : Slot b h => Fin W)
        (fun _ => basis (fun _ => false)) = basis (fun _ => false) := by
  classical
  funext x
  by_cases eq : x = fun _ => false
  · subst x
    simp [ParallelKetFamilies.productKet,basis]
  · unfold ParallelKetFamilies.productKet
    have ex : ∃ w, x w ≠ false := by
      by_contra! h
      exact eq (funext h)
    obtain ⟨⟨i,w⟩,different⟩ := ex
    rw [show basis (fun _ => false) x = 0 by simp [basis,eq]]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have restriction : (fun j => x ⟨i,j⟩) ≠ fun _ => false := by
      intro eq
      exact different (congrFun eq w)
    simp [basis,restriction]

/-- All terminal children are prepared concurrently, even when some
have a different probe size or require a different finite template. -/
theorem terminalBank_exists (K b h : ℕ) (two : 2 ≤ K)
    (prepared : ∀ i : RadixColumn.Site b,
      FixedPrepared (RadixColumn.Size b) i.2.val (workWidth K b)) :
    ∃ (p : Program (Fin (bankWidth b h (workWidth K b)))) (z : ℂ),
      depth p ≤ Manuscript.depthBound ∧ ‖z‖ = 1 ∧
      run p (basis (fun _ => false)) = z • relabel (chart b h (workWidth K b))
        (ParallelKetFamilies.productKet (fun i : Slot b h => paddedTarget K b two i.2)) := by
  classical
  choose q z qd zn qr using fun i : Slot b h => localPrepared K b two i.2 (prepared i.2)
  let e := chart b h (workWidth K b)
  let bank := ParallelKetFamilies.family q
  refine ⟨bank.map (Layer.rename e.toEmbedding),∏ i,z i,?_,?_,?_⟩
  · simpa only [bank,depth,List.length_map] using
      ParallelKetFamilies.depth_family q _ qd
  · simp [norm_prod,zn]
  · rw [← ParallelKetFamilies.relabel_zero_basis e,rename_run,← zero_product (workWidth K b) b h]
    change relabel e (run (ParallelKetFamilies.family q) _) = _
    rw [ParallelKetFamilies.family_exact,show (fun i => run (q i) (basis (fun _ => false))) =
      (fun i => z i • paddedTarget K b two i.2) from funext qr]
    funext w
    simp [e,relabel,ParallelKetFamilies.productKet,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]

/-- The gate bytes decode to a native constant-depth preparation of the
whole bank, including every count target and every assigned probe. -/
def EmitsBank (machine : Transducer) (t : Input) (K b h : ℕ) (two : 2 ≤ K) : Prop :=
  ∃ (p : Program (Fin (bankWidth b h (workWidth K b)))) (z : ℂ),
    read (machine.output t).toList = some ⟨_,p⟩ ∧ depth p ≤ Manuscript.depthBound ∧ ‖z‖ = 1 ∧
    run p (basis (fun _ => false)) = z • relabel (chart b h (workWidth K b))
      (ParallelKetFamilies.productKet (fun i : Slot b h => paddedTarget K b two i.2))

/-- The cutoff comes from the actual recursive base range. Input and
nonterminal radices may grow with the input length. -/
theorem emitTerminalBank (F K h : ℕ) (two : 2 ≤ K) (pos : 0 < F) (level : Query)
    (base : ∀ b, scale b < 2^(cutoffExponent F) → ∀ i : RadixColumn.Site b,
      FixedPrepared (RadixColumn.Size b) i.2.val (workWidth K b)) :
    ∃ machine : Transducer, (∃ C, ∀ n, machine.workspaceBits n ≤ C*Nat.clog 2 (n+2)) ∧
      ∀ (t : Input), 2 ≤ t.length → level.eval t 0 ≤ t.length.log2 →
        levelScale F t.length (level.eval t 0+1) < 2^(cutoffExponent F) →
        EmitsBank machine t K (radixDigits F t.length (level.eval t 0)) h two := by
  classical
  let Contract (b : ℕ) (code : List Bool) := scale b < 2^(cutoffExponent F) →
    ∃ (p : Program (Fin (bankWidth b h (workWidth K b)))) (z : ℂ),
      read code = some ⟨_,p⟩ ∧ depth p ≤ Manuscript.depthBound ∧ ‖z‖ = 1 ∧
      run p (basis (fun _ => false)) = z • relabel (chart b h (workWidth K b))
        (ParallelKetFamilies.productKet (fun i : Slot b h => paddedTarget K b two i.2))
  have tapes (b : ℕ) : ∃ code, Contract b code := by
    by_cases small : scale b < 2^(cutoffExponent F)
    · obtain ⟨p,z,dp,hz,act⟩ := terminalBank_exists K b h two (base b small)
      exact ⟨(encode p).bits,fun _ => ⟨p,z,read_encode_bits p,dp,hz,act⟩⟩
    · exact ⟨[],fun hs => (small hs).elim⟩
  choose code correct using tapes
  let machine := selectBounded (cutoffExponent F) (.reindex (radixDigitsQuery F) level)
    (fun b => literalTape (code b))
  refine ⟨machine,⟨_,machine.workspaceBits_le⟩,fun t size levelFit => ?_⟩
  intro terminal
  let b := radixDigits F t.length (level.eval t 0)
  have scaleEq : levelScale F t.length (level.eval t 0+1) = scale b := by
    change 2^(2*b) = (2^b)^2
    rw [← pow_mul,Nat.mul_comm]
  have small : scale b < 2^(cutoffExponent F) := scaleEq ▸ terminal
  have digitFit : b ≤ cutoffExponent F := by
    have e : 2*b < cutoffExponent F := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      simpa only [scale,← pow_mul,Nat.mul_comm b 2] using small
    omega
  have chosen := radixDigitsQuery_eval F pos t size (level.eval t 0) levelFit
  have output : machine.output t = Input.ofList (code b) := by
    rw [show machine = selectBounded (cutoffExponent F) (.reindex (radixDigitsQuery F) level)
        (fun b => literalTape (code b)) from rfl,selectBounded_output _ _ _ _ _ chosen digitFit,
      literalTape_output]
  unfold EmitsBank
  rw [output,Input.toList_ofList]
  exact correct b small

open Exact.SumCosetPrep in
/-- One fixed transducer builds the complete signed-resource bank at the
last active level, from zero, at the safe-radix construction's charged
width. It finds that level on the original input. The templates are fixed
by the already proved preparation theorem at the finite base range. -/
theorem emitLastActiveBank :
    ∃ F A E : ℕ, 0 < F ∧ ∃ two : 2 ≤ widthExponent F A E,
      ∃ machine : Transducer, (∃ C, ∀ n, machine.workspaceBits n ≤ C*Nat.clog 2 (n+2)) ∧
        ∀ (t : Input), cutoffExponent F ≤ t.length.log2 →
          let i := (terminalLevelQuery F).eval t 0
          EmitsBank machine t (widthExponent F A E) (radixDigits F t.length i)
            (2*cutoffExponent F) two ∧
          bankWidth (radixDigits F t.length i) (2*cutoffExponent F)
            (workWidth (widthExponent F A E) (radixDigits F t.length i)) ≤
              t.length^(2*cutoffExponent F+4+widthExponent F A E) := by
  obtain ⟨F,A,E,pos,prepared⟩ := prepared_at_explicit_width
  let K := widthExponent F A E
  have Kpos : 0 < K := by
    obtain ⟨a,p,dep,room,z,norm,act⟩ := prepared 2 1 0 (by decide) (by decide)
    by_contra! h
    have zero : K = 0 := by omega
    change Fintype.card ((Fin (1+1) × Fin (0+1)) ⊕ a.Wire) ≤ 2^K at room
    rw [zero,pow_zero,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at room
    omega
  have two : 2 ≤ K := by
    have even : K = 2*(F*(A+E)) := by unfold K widthExponent; rw [Nat.mul_assoc]
    omega
  obtain ⟨machine,space,out⟩ := emitTerminalBank F K (2*cutoffExponent F) two pos
    (terminalLevelQuery F) (fun b _ i => fixed_workspace
      (prepared (scale b) (RadixColumn.Size b) i.2.val (countRows b).le (fits b i)))
  refine ⟨F,A,E,pos,two,machine,space,fun t nonbase => ?_⟩
  let i := (terminalLevelQuery F).eval t 0
  have size : 2 ≤ t.length := by
    have exponent : 1 ≤ t.length.log2 := by unfold cutoffExponent at nonbase; omega
    have nz : t.length ≠ 0 := by intro n; simp [n] at exponent
    exact (Nat.le_log2 nz).mp exponent
  obtain ⟨levelFit,active,closed⟩ := terminalLevelQuery_eval F pos t size nonbase
  refine ⟨out t size levelFit closed,?_⟩
  have scales : levelScale F t.length (i+1) = scale (radixDigits F t.length i) :=
    (levelScale_step pos active).2.1
  simpa only [scales] using bankWidth_poly F A E t.length i (2*cutoffExponent F) pos active size

end DepthReduction.Uniform.ShorCountTerminalBank

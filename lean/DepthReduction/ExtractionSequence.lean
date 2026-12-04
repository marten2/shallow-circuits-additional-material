module

public import DepthReduction.ExtractionContraction
public import DepthReduction.FrameSize

/-! # Ordered extraction through all old banks

At each old occurrence, both the native extraction tuple and the new
frame use the same axis order and terminal write address as the pairing
compiler. The original boundary Hadamards accumulate into one final mask.
-/

@[expose] public section

namespace DepthReduction.Circuit.ExtractionClifford
open Bank Pairing

structure Item (n : ℕ) where
  site : OldSite (Fin n)
  basis : Fin n → Bool

def Item.query (u : Item n) := u.site.axes.get

def Item.targets (u : Item n) : List (Axis (Fin n) Wire) :=
  (List.finRange u.site.axes.length).map fun (i : Fin u.site.axes.length) =>
    ⟨u.query i,.terminal u.site.id i,u.basis (u.query i)⟩

def Item.records (u : Item n) (r : Wire → Bool) (i : Fin u.site.axes.length) :=
  r (.terminal u.site.id i)

def monomial (z : Fin k → Bool) := (List.finRange k).all z

noncomputable def Item.sign (u : Item n) := bankSign u.basis u.query monomial

noncomputable def Item.read (u : Item n) (past : List (Axis (Fin n) Wire)) (r : Wire → Bool) :=
  let x := u.basis ∘ u.query
  let d := fun i => offset (u.query i) (x i) past r
  probeBranch u.query x (u.records r) (fun z => monomial (fun i => xor (z i) (d i)))

private theorem targets_word (u : Item n) (r : Wire → Bool) (φ : Ket (Fin n)) :
    word u.targets r φ =
      word (siteAxes u.query (u.basis ∘ u.query) (List.finRange u.site.axes.length)) (u.records r) φ := by
  let ports := fun (i : Fin u.site.axes.length) =>
    (⟨u.query i,.terminal u.site.id i,u.basis (u.query i)⟩ : Axis _ Wire)
  have go (is : List (Fin u.site.axes.length)) (ψ : Ket (Fin n)) :
      word (is.map ports) r ψ = word (siteAxes u.query (u.basis ∘ u.query) is) (u.records r) ψ := by
    induction is generalizing ψ with
    | nil => rfl
    | cons i is ih =>
      change word (is.map ports) r ((ports i).action r ψ) = _
      exact ih _
  exact go _ _

theorem Item.contract (u : Item n) (past : List (Axis (Fin n) Wire)) (r : Wire → Bool) (ψ : Ket (Fin n)) :
    u.read past r (word past r ψ) =
      Slots.scale ^ u.site.axes.length • word (past++u.targets) r (u.sign ψ) := by
  rw [read,probeBranch_apply,word_append,targets_word]
  exact branch_operator u.basis u.query (u.records r) past r monomial ψ

noncomputable def contract (r : Wire → Bool) (past : List (Axis (Fin n) Wire)) :
    List (Item n) → Ket (Fin n) →ₗ[ℂ] Ket (Fin n)
  | [] => LinearMap.id
  | u::us => (contract r (past++u.targets) us).comp (u.read past r)

noncomputable def signs : List (Item n) → Ket (Fin n) →ₗ[ℂ] Ket (Fin n)
  | [] => LinearMap.id
  | u::us => (signs us).comp u.sign

def arityCount (us : List (Item n)) := (us.map (fun u => u.site.axes.length)).sum

theorem contract_exact (us : List (Item n)) (past : List (Axis (Fin n) Wire)) (r : Wire → Bool)
    (ψ : Ket (Fin n)) : contract r past us (word past r ψ) =
      Slots.scale^(arityCount us) • word (past++us.flatMap Item.targets) r (signs us ψ) := by
  induction us generalizing past ψ with
  | nil => simp [signs,contract,arityCount]
  | cons u us ih =>
    simp only [contract,LinearMap.comp_apply,Item.contract,map_smul,ih,smul_smul,
      signs,arityCount,List.map_cons,List.sum_cons,pow_add,List.flatMap_cons,List.append_assoc]

/-- Enumerate in exactly the old bank order, changing coordinates only at
the old outgoing cut. -/
def enumerate (j : ℕ) (basis : Fin n → Bool) (cut : ℕ → Fin n → Bool) :
    List (Poly (Fin n)) → List (Item n)
  | [] => []
  | p::ps => (number j p).map (fun s => ⟨s,basis⟩) ++
      enumerate (j+1) (fun q => xor (basis q) (cut (j+1) q)) cut ps

def finalMask (j : ℕ) (basis : Fin n → Bool) (cut : ℕ → Fin n → Bool) :
    List (Poly (Fin n)) → Fin n → Bool
  | [] => basis
  | _::ps => finalMask (j+1) (fun q => xor (basis q) (cut (j+1) q)) cut ps

noncomputable def oldSteps (j : ℕ) (cut : ℕ → Fin n → Bool) : List (Poly (Fin n)) → List (TerminalChain.Step (Fin n))
  | [] => []
  | p::ps => ⟨p,TerminalChain.boundary (cut (j+1))⟩ :: oldSteps (j+1) cut ps

noncomputable def Hmask (b : Fin n → Bool) := linearRun [NativePauli.gates .H b]

private theorem H_eigen (b c y : Fin n → Bool) :
    Hmask c (eigenstate b y) = eigenstate (fun q => xor (b q) (c q)) y := by
  rw [Hmask,linearRun_apply,run_singleton,eigenstate,NativePauli.layer_product]
  apply congrArg NativePauli.product; funext i
  cases hb : b i <;> cases hc : c i <;> simp [NativePauli.Kind.single,Slots.H_twice,hb,hc]

private theorem boundary_H (c : Fin n → Bool) (ψ : Ket (Fin n)) :
    run [TerminalChain.boundary c] ψ = Hmask c ψ := by
  obtain ⟨a,h⟩ := eigenstate_span (fun _ => false) ψ
  rw [←linearRun_apply,h,map_sum,map_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [map_smul,map_smul,H_eigen,linearRun_apply,run_singleton]
  congr 1
  let qs := Finset.univ.filter (fun i => c i)
  change sweep (qs.toList.map NativePauli.Kind.H.gate) (NativePauli.product _) = NativePauli.product _
  rw [NativePauli.sweep_product _ _ qs.nodup_toList]
  apply congrArg NativePauli.product; funext i
  cases h : c i <;> simp [qs,h,NativePauli.Kind.single]

private theorem H_add (b c : Fin n → Bool) (ψ : Ket (Fin n)) :
    Hmask c (Hmask b ψ) = Hmask (fun q => xor (b q) (c q)) ψ := by
  obtain ⟨a,h⟩ := eigenstate_span (fun _ => false) ψ
  rw [h,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl; intro y _
  simp only [map_smul,H_eigen,Bool.false_xor]

private theorem signs_append (us vs : List (Item n)) (ψ : Ket (Fin n)) :
    signs (us++vs) ψ = signs vs (signs us ψ) := by
  induction us generalizing ψ with
  | nil => rfl
  | cons u us ih => exact ih _

private theorem one_bank (p : Poly (Fin n)) (j : ℕ) (b : Fin n → Bool) (ψ : Ket (Fin n)) :
    Hmask b (signs ((number j p).map (fun s => ⟨s,b⟩)) ψ) = NativeBank.action p (Hmask b ψ) := by
  have term (s : OldSite (Fin n)) (y : Fin n → Bool) :
      (Item.sign ⟨s,b⟩) (eigenstate b y) = Slots.phase (s.axes.all y) • eigenstate b y := by
    rw [Item.sign,bankSign_eigen]
    simp [monomial,Item.query,←List.all_map]
  have all (ss : List (OldSite (Fin n))) (y : Fin n → Bool) :
      signs (ss.map fun s => ⟨s,b⟩) (eigenstate b y) =
        Slots.phase (eval (ss.map OldSite.axes) y) • eigenstate b y := by
    induction ss with
    | nil => simp [signs,eval,Slots.phase]
    | cons s ss ih =>
      simp only [List.map_cons,signs,LinearMap.comp_apply,term,map_smul,ih,smul_smul]
      congr 1
      change _ = Slots.phase (xor (s.axes.all y) (eval (ss.map OldSite.axes) y))
      cases s.axes.all y <;> cases eval (ss.map OldSite.axes) y <;> norm_num [Slots.phase]
  let N := number j p
  obtain ⟨a,h⟩ := eigenstate_span b ψ
  have onState (y : Fin n → Bool) : Hmask b (eigenstate b y) = NativeBank.basis y := by
    rw [H_eigen,NativePauli.basis_product]; simp [eigenstate]
  have diagonal (x y : Fin n → Bool) :
      Slots.phase (eval p y) * NativeBank.basis y x = Slots.phase (eval p x) * NativeBank.basis y x := by
    by_cases e : x=y <;> simp [e,NativeBank.basis]
  rw [h,map_sum,map_sum,map_sum]
  funext x
  simp only [Finset.sum_apply,map_smul,all,number_axes,onState,Pi.smul_apply,smul_eq_mul,
    NativeBank.action,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [diagonal x y]; ring

theorem signs_execute (ps : List (Poly (Fin n))) (j : ℕ) (b : Fin n → Bool) (cut : ℕ → Fin n → Bool)
    (ψ : Ket (Fin n)) : Hmask (finalMask j b cut ps) (signs (enumerate j b cut ps) ψ) =
      TerminalChain.execute (oldSteps j cut ps) (Hmask b ψ) := by
  induction ps generalizing j b ψ with
  | nil => rfl
  | cons p ps ih =>
    rw [enumerate,signs_append,finalMask,ih,←H_add,one_bank]
    rw [←boundary_H]; rfl

private theorem H_zero (ψ : Ket (Fin n)) : Hmask (fun _ => false) ψ = ψ := by
  simp [Hmask,linearRun_apply,run_singleton,NativePauli.gates]

def Axis.movePort (address : Wire → R) (u : Axis (Fin n) Wire) : Axis (Fin n) R :=
  ⟨u.data,address u.port,u.x⟩

private theorem moved_word (address : Wire → R) (us : List (Axis (Fin n) Wire)) (r : R → Bool) (ψ : Ket (Fin n)) :
    word (us.map (Axis.movePort address)) r ψ = word us (r ∘ address) ψ := by
  induction us generalizing ψ with
  | nil => rfl
  | cons u us ih => exact ih _

variable [DecidableEq R] [Fintype R]

private theorem basis_slices (φ : Ket (A ⊕ R)) :
    φ = ∑ r : R → Bool, tensor (slice φ r) (NativeBank.basis r) := by
  classical funext x
  have eq : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
  simp [slice,tensor,Finset.sum_apply,NativeBank.basis,mul_ite,eq]

private theorem data_run (p : Program (Fin n)) (r : R → Bool) (φ : Ket (Fin n ⊕ R)) :
    slice (run (parallel p ([] : Program R)) φ) r = run p (slice φ r) := by
  have runAll : run (parallel p ([] : Program R)) φ =
      ∑ s : R → Bool, tensor (run p (slice φ s)) (NativeBank.basis s) := by
    conv_lhs => rw [basis_slices φ,←linearRun_apply,map_sum]
    exact Finset.sum_congr rfl (fun s _ => by rw [linearRun_apply,parallel_run,run_nil])
  classical funext x
  rw [runAll]
  simp only [slice,Finset.sum_apply,tensor,NativeBank.basis]
  rw [Finset.sum_eq_single r]
  · simp [Function.comp_def]
  · intro s _ ne
    rw [ite_eq_right (show Sum.elim x r ∘ Sum.inr ≠ s from Ne.symm ne),mul_zero]
  · simp

/-- Restoration at the final boundary. Address maps allow the finite physical
record register to contain extra probe, catalyst and routing qubits. -/
noncomputable def finalCorrection (ps : List (Poly (Fin n))) (cut : ℕ → Fin n → Bool) (address : Wire → R) :=
  let us := enumerate 0 (fun _ => false) cut ps
  let axes := (us.flatMap Item.targets).map (Axis.movePort address)
  interactions axes.reverse ++ parallel [NativePauli.gates .H (finalMask 0 (fun _ => false) cut ps)] ([] : Program R)

omit [Fintype R] in
theorem finalCorrection_clifford (ps : List (Poly (Fin n))) (cut : ℕ → Fin n → Bool) (address : Wire → R) :
    GeneralClifford.IsClifford (finalCorrection ps cut address) := by
  intro l hl g hg i eq
  rcases List.mem_append.mp hl with front|back
  · exact clifford _ l front g hg i eq
  · subst g
    obtain rfl : l = parallelLayer (NativePauli.gates .H _) idle := by simpa [parallel] using back
    simp [parallelLayer,idle,Layer.rename,NativePauli.gates,NativePauli.Kind.gate,Gate.rename] at hg

/-- Any coherent bank implementation yielding the generated extraction
branches is restored to the exact original bank-chain action on data.
The residual amplitudes depend only on the record. -/
theorem sequence_restore (ps : List (Poly (Fin n))) (cut : ℕ → Fin n → Bool) (address : Wire → R)
    (φ : Ket (Fin n ⊕ R)) (ψ : Ket (Fin n)) (amplitude : (R → Bool) → ℂ)
    (branches : ∀ r, slice φ r =
      amplitude r • contract (r ∘ address) [] (enumerate 0 (fun _ => false) cut ps) ψ) :
    run (finalCorrection ps cut address) φ =
      tensor (TerminalChain.execute (oldSteps 0 cut ps) ψ)
        (fun r => amplitude r * Slots.scale^(arityCount (enumerate 0 (fun _ => false) cut ps))) := by
  let us := enumerate 0 (fun _ => false) cut ps
  let all := (us.flatMap Item.targets).map (Axis.movePort address)
  have go (r : R → Bool) :
      slice (run (finalCorrection ps cut address) φ) r =
        (amplitude r * Slots.scale^(arityCount us)) • TerminalChain.execute (oldSteps 0 cut ps) ψ := by
    have frame := contract_exact us [] (r ∘ address) ψ
    change contract (r ∘ address) [] us ψ = Slots.scale^(arityCount us) •
      word (us.flatMap Item.targets) (r ∘ address) (signs us ψ) at frame
    rw [← moved_word address] at frame
    rw [finalCorrection,run_append,data_run,forward,branches,frame,smul_smul,word_scale,inverse_word]
    rw [←linearRun_apply,map_smul]
    change _ • Hmask (finalMask 0 (fun _ => false) cut ps) (signs (enumerate 0 (fun _ => false) cut ps) ψ) = _
    rw [signs_execute,H_zero]
  funext x
  have eq := congrFun (go (x ∘ Sum.inr)) (x ∘ Sum.inl)
  have whole : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext i; cases i <;> rfl
  simpa only [slice,whole,Pi.smul_apply,smul_eq_mul,tensor,mul_comm (amplitude _ * _)] using eq

end DepthReduction.Circuit.ExtractionClifford

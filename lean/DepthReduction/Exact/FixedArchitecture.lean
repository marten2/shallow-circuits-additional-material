module

public import DepthReduction.Exact.SelectTDepth

/-! # Coherent programming of fixed native gate locations -/

@[expose] public section

namespace DepthReduction.Exact.Select

open Circuit NativeBank Manuscript FanoutExpansion SmallRegister
open Circuit.FamilyPreparation (Bundle)
open SmallRegister.IntervalSelect (dispatch)
open SmallRegister.MixedSelectorClock (pairMap pairMap_tensor)
open SmallRegister.CleanClockBatch (batchMap bundle_card)
open SmallRegister.NSYBranches (cleanKetLinear)
open Paper.Composition (Register)
open scoped Nat

noncomputable section

/-- The three-bit gate code has identity at the unused labels.
The fixed ordered ports permit either placement or direction of CNOT. -/
def gateChoice (j : Fin 8) : Program (Fin 2) :=
  match j.val with
  | 1 => serial [.H 0]
  | 2 => serial [.S 0]
  | 3 => serial [.T 0]
  | 4 => serial [.cnot 0 1 (by decide)]
  | _ => []

abbrev GateSite := Fin 2 ⊕ Fin 3

def gateSiteMap : Ket GateSite →ₗ[ℂ] Ket GateSite where
  toFun := dispatch (fun a => linearRun (gateChoice (IntervalFlags.addressEquiv 3 a)))
  map_add' f g := by
    funext x
    unfold dispatch
    have hs : Spectator.slice (f+g) (x ∘ Sum.inr) =
        Spectator.slice f (x ∘ Sum.inr) + Spectator.slice g (x ∘ Sum.inr) := rfl
    rw [hs,map_add]
    rfl
  map_smul' z f := by
    funext x
    unfold dispatch
    have hs : Spectator.slice (z • f) (x ∘ Sum.inr) = z • Spectator.slice f (x ∘ Sum.inr) := rfl
    rw [hs,map_smul]
    rfl

/-- A basis gate code is returned unchanged, with the selected native
operation on the two data ports. -/
theorem gateSite_basis_code (a : Fin 3 → Bool) (ψ : Ket (Fin 2)) :
    gateSiteMap (tensor ψ (basis a)) =
      tensor (run (gateChoice (IntervalFlags.addressEquiv 3 a)) ψ) (basis a) := by
  change dispatch (fun x => linearRun (gateChoice (IntervalFlags.addressEquiv 3 x)))
    (tensor ψ (basis a)) = _
  rw [dispatch_tensor_basis,linearRun_apply]

/-- A local programmable gate with fixed ordinary depth and width. -/
theorem gate_site_ordinary :
    ∃ (R : Register) (p : Program (GateSite ⊕ R.Wire)), OrdinaryProgram p ∧
      ∀ ψ, run p (cleanInput ψ) = cleanInput (gateSiteMap ψ) := by
  obtain ⟨_,_,_,_,_,_,_,build⟩ := native_select_ct_clean
  have hp (j : Fin 8) : depth (gateChoice j) ≤ 1 := by
    fin_cases j <;> decide
  obtain ⟨R,p,_,_,pa⟩ := build 3 gateChoice 1 hp
  obtain ⟨u,_,_,uo,ua⟩ := expand_program p (Fintype.card (GateSite ⊕ R.Wire))
    (fun _ _ g _ => Finset.card_le_univ g.support)
  exact ⟨R,u,uo,fun ψ => (ua _).trans (pa ψ)⟩

private def combine {A B X Y : Type} [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]
    (p : Program (A ⊕ X)) (q : Program (B ⊕ Y)) : Program ((A ⊕ B) ⊕ (X ⊕ Y)) :=
  (parallel p q).map (Layer.rename (parallelLayout A B X Y).toEmbedding)

private theorem combine_exact {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]
    (p : Program (A ⊕ X)) (q : Program (B ⊕ Y)) (P : Ket A →ₗ[ℂ] Ket A) (Q : Ket B →ₗ[ℂ] Ket B)
    (hp : ∀ ψ, run p (cleanInput ψ) = cleanInput (P ψ))
    (hq : ∀ ψ, run q (cleanInput ψ) = cleanInput (Q ψ))
    (ψ : Ket (A ⊕ B)) :
    run (combine p q) (cleanInput ψ) = cleanInput (pairMap P Q ψ) := by
  let r := combine p q
  let left := (linearRun r).comp (cleanKetLinear (L := A ⊕ B) (R := X ⊕ Y))
  let right := (cleanKetLinear (L := A ⊕ B) (R := X ⊕ Y)).comp (pairMap P Q)
  suffices h : left ψ = right ψ by
    simpa only [left,right,r,LinearMap.comp_apply,linearRun_apply,cleanKetLinear,
      LinearMap.coe_mk,AddHom.coe_mk] using h
  have prod (a : Ket A) (b : Ket B) : left (tensor a b) = right (tensor a b) := by
    simp only [left,right,r,LinearMap.comp_apply,linearRun_apply,cleanKetLinear,
      LinearMap.coe_mk,AddHom.coe_mk]
    rw [pairMap_tensor,← parallelLayout_clean_tensor a b,combine,rename_run,
      parallel_run,hp,hq,parallelLayout_clean_tensor]
  have exp : ψ = ∑ t : B → Bool, tensor (Spectator.slice ψ t) (basis t) := by
    funext x
    have cfg : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext j; cases j <;> rfl
    simp [tensor,basis,Spectator.slice,mul_ite,cfg]
  rw [exp,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => prod _ _)

abbrev SiteWires (s : ℕ) := Bundle (fun _ : Unit => GateSite) (List.replicate s ())

private abbrev SiteWork (R : Register) (s : ℕ) :=
  Bundle (fun _ : Unit => R.Wire) (List.replicate s ())

private theorem sites_parallel (R : Register) (p : Program (GateSite ⊕ R.Wire)) (po : OrdinaryProgram p)
    (pa : ∀ ψ, run p (cleanInput ψ) = cleanInput (gateSiteMap ψ)) (s : ℕ) :
    ∃ q : Program (SiteWires s ⊕ SiteWork R s), OrdinaryProgram q ∧ depth q ≤ depth p ∧
      ∀ ψ, run q (cleanInput ψ) =
        cleanInput (batchMap (fun _ => gateSiteMap) (List.replicate s ()) ψ) := by
  induction s with
  | zero => exact ⟨[],by simp [OrdinaryProgram],Nat.zero_le _,fun _ => rfl⟩
  | succ s ih =>
    obtain ⟨q,qo,qd,qa⟩ := ih
    refine ⟨combine p q,ordinary_rename _ (ordinary_parallel _ _ po qo),?_,
      combine_exact p q _ _ pa qa⟩
    change depth (combine p q) ≤ depth p
    exact (show depth (combine p q) = depth (parallel p q) from List.length_map _).le.trans
      ((parallel_depth p q).le.trans (max_le le_rfl qd))

/-- Each layer partitions the common logical register into disjoint
ordered gate sites and idle wires. The three gate-code wires are part
of each site's input and output, and may be in superposition. -/
structure FixedClock (W : Type) where
  slots : ℕ
  idle : Register
  layout : SiteWires slots ⊕ idle.Wire ≃ W

def FixedClock.act {W : Type} (l : FixedClock W) (ψ : Ket W) : Ket W :=
  relabel l.layout ((pairMap (batchMap (fun _ => gateSiteMap) (List.replicate l.slots ()))
    LinearMap.id) (relabel l.layout.symm ψ))

private theorem rename_clean_data {W V A : Type} [Fintype A]
    (e : W ≃ V) (ψ : Ket W) :
    relabel (Equiv.sumCongr e (Equiv.refl A)) (cleanInput ψ) =
      cleanInput (A := A) (relabel e ψ) := rfl

private theorem compile_fixed_clock {W : Type} [Fintype W] [DecidableEq W]
    (R : Register) (p : Program (GateSite ⊕ R.Wire)) (po : OrdinaryProgram p)
    (pa : ∀ ψ, run p (cleanInput ψ) = cleanInput (gateSiteMap ψ)) (l : FixedClock W) :
    ∃ (A : Register) (q : Program (W ⊕ A.Wire)), OrdinaryProgram q ∧ depth q ≤ depth p ∧
      Fintype.card A.Wire ≤ Fintype.card W*Fintype.card R.Wire ∧
      ∀ ψ, run q (cleanInput ψ) = cleanInput (l.act ψ) := by
  obtain ⟨u,uo,ud,ua⟩ := sites_parallel R p po pa l.slots
  let A : Register := ⟨SiteWork R l.slots ⊕ Empty,inferInstance,inferInstance⟩
  let e := Equiv.sumCongr l.layout (Equiv.refl A.Wire)
  let v := combine u ([] : Program (l.idle.Wire ⊕ Empty))
  refine ⟨A,v.map (Layer.rename e.toEmbedding),ordinary_rename _
    (ordinary_rename _ (ordinary_parallel _ _ uo (by simp [OrdinaryProgram]))),?_,?_,fun ψ => ?_⟩
  · rw [show depth (v.map _) = depth v from List.length_map _]
    change depth (combine u []) ≤ depth p
    rw [combine,show depth (List.map _ (parallel u [])) = depth (parallel u []) from List.length_map _,
      parallel_depth]
    exact (max_eq_left (Nat.zero_le _)).le.trans ud
  · have sc := Fintype.card_congr l.layout
    have count : Fintype.card (SiteWires l.slots) = 5*l.slots := by
      unfold SiteWires
      rw [bundle_card,List.map_replicate,List.sum_replicate]
      simp [GateSite,Nat.mul_comm]
    have slots_le : l.slots ≤ Fintype.card W := by
      rw [Fintype.card_sum,count] at sc
      omega
    change Fintype.card (SiteWork R l.slots ⊕ Empty) ≤ _
    simp only [Fintype.card_sum,Fintype.card_empty,Nat.add_zero]
    unfold SiteWork
    rw [bundle_card,List.map_replicate,List.sum_replicate,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ slots_le
  · let ξ := relabel l.layout.symm ψ
    have hξ : relabel l.layout ξ = ψ := by
      funext x
      simp [ξ,relabel,Function.comp_def]
    rw [← hξ,← rename_clean_data l.layout ξ,rename_run]
    rw [show v = combine u ([] : Program (l.idle.Wire ⊕ Empty)) from rfl,
      combine_exact u [] _ LinearMap.id ua (fun _ => rfl),rename_clean_data]
    rw [hξ]
    rfl

/-- Controlled circuit semantics, preserving every gate-choice wire. -/
def fixedArchitectureAction {W : Type} (ls : List (FixedClock W)) (ψ : Ket W) : Ket W :=
  ls.foldl (fun ψ l => l.act ψ) ψ

private theorem ordinary_shared {W A B : Type} [DecidableEq W] [DecidableEq A] [DecidableEq B]
    (p : Program (W ⊕ A)) (q : Program (W ⊕ B)) (po : OrdinaryProgram p) (qo : OrdinaryProgram q) :
    OrdinaryProgram (onSharedData p q) :=
  ordinary_append (ordinary_rename _ (ordinary_parallel _ _ po (by simp [OrdinaryProgram])))
    (ordinary_rename _ (ordinary_rename _ (ordinary_parallel _ _ qo (by simp [OrdinaryProgram]))))

/-- Place the fixed-size programmable sites in parallel, allocating
fresh work per layer and returning it all to zero. -/
theorem fixed_architecture_ordinary :
    ∃ K C : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (ls : List (FixedClock W)),
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        OrdinaryProgram q ∧ depth q ≤ K*ls.length ∧
        Fintype.card R.Wire ≤ C*Fintype.card W*ls.length ∧
        ∀ ψ, run q (cleanInput ψ) = cleanInput (fixedArchitectureAction ls ψ) := by
  obtain ⟨R,p,po,pa⟩ := gate_site_ordinary
  refine ⟨depth p,Fintype.card R.Wire,fun {W} _ _ ls => ?_⟩
  induction ls with
  | nil => exact ⟨⟨Empty,inferInstance,inferInstance⟩,[],by simp [OrdinaryProgram],
      Nat.zero_le _,by simp,fun _ => rfl⟩
  | cons l ls ih =>
    obtain ⟨A,u,uo,ud,uw,ua⟩ := compile_fixed_clock R p po pa l
    obtain ⟨B,v,vo,vd,vw,va⟩ := ih
    refine ⟨A.sum B,onSharedData u v,ordinary_shared _ _ uo vo,?_,?_,
      fun ψ => onSharedData_exact _ _ _ _ ua va ψ⟩
    · rw [onSharedData_depth,List.length_cons,Nat.mul_succ]
      exact (Nat.add_le_add ud vd).trans_eq (Nat.add_comm ..)
    · change Fintype.card (A.Wire ⊕ B.Wire) ≤ _
      rw [Fintype.card_sum,List.length_cons,Nat.mul_succ]
      exact (Nat.add_le_add uw vw).trans_eq (by ring)

private theorem fixed_width_poly (a b K C B k : ℕ) :
    AbsoluteCollapse.PolynomialWidth (fun n => a*
      ((n+C*n*(B*(n+2))+1)*(K*(B*(n+2))+1))^8*(n+2)^(b*k)) := by
  let n := AbsoluteCollapse.PolynomialWidth.identity
  let c := AbsoluteCollapse.PolynomialWidth.constant
  have d : AbsoluteCollapse.PolynomialWidth (fun n => B*(n+2)) := (c B).mul (n.add (c 2))
  have w : AbsoluteCollapse.PolynomialWidth (fun n => n+C*n*(B*(n+2))+1) :=
    (n.add (((c C).mul n).mul d)).add (c 1)
  have t : AbsoluteCollapse.PolynomialWidth (fun n => K*(B*(n+2))+1) := ((c K).mul d).add (c 1)
  exact ((c a).mul ((w.mul t).pow 8)).mul ((n.add (c 2)).pow (b*k))

/-- Compile the entire fixed architecture at the absolute fanout
depth. The logical width counts both data and gate-code wires. -/
theorem fixed_arch_universal_sim (B : ℕ) :
    ∃ P E : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (ls : List (FixedClock W)), (ls.length+1)^2 ≤ B*(Fintype.card W+2).log2 →
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        Clean q (fixedArchitectureAction ls) ∧ depth q ≤ 144 ∧
          Fintype.card (W ⊕ R.Wire) ≤ P*(Fintype.card W+4)^E := by
  obtain ⟨K,C,build⟩ := fixed_architecture_ordinary
  let compiler := DepthCompiler.direct144
  let k := (K+1)^2*B
  let bound (n : ℕ) := compiler.widthFactor*
    ((n+C*n*(B*(n+2))+1)*(K*(B*(n+2))+1))^8*(n+2)^(compiler.ordinaryExponent*k)
  have poly : AbsoluteCollapse.PolynomialWidth bound := fixed_width_poly _ _ _ _ _ _
  obtain ⟨P,E,cap⟩ := poly
  refine ⟨P,E,fun {W} _ _ ls h => ?_⟩
  let n := Fintype.card W
  let D := ls.length
  have size_d : D ≤ B*(n+2) :=
    (by dsimp [D]; nlinarith : D ≤ (D+1)^2).trans
      (h.trans (Nat.mul_le_mul_left _ (Nat.log2_le_self _)))
  have square : (K*D+1)^2 ≤ k*(n+2).log2 := by
    calc
      _ ≤ ((K+1)*(D+1))^2 := Nat.pow_le_pow_left (by nlinarith) _
      _ = (K+1)^2*(D+1)^2 := mul_pow ..
      _ ≤ _ := by
        rw [show k*(n+2).log2 = (K+1)^2*(B*(n+2).log2) from by simp [k,Nat.mul_assoc]]
        exact Nat.mul_le_mul_left _ h
  have exp : 2^(compiler.ordinaryExponent*(K*D+1)^2) ≤ (n+2)^(compiler.ordinaryExponent*k) := by
    calc
      _ ≤ 2^(compiler.ordinaryExponent*(k*(n+2).log2)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ square)
      _ = (2^(n+2).log2)^(compiler.ordinaryExponent*k) := by
        rw [← pow_mul,← Nat.mul_assoc, Nat.mul_comm (n+2).log2]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  obtain ⟨R,q,qo,qd,qw,qa⟩ := build ls
  have size : Fintype.card (W ⊕ R.Wire) ≤ n+C*n*D := by
    rw [Fintype.card_sum]
    exact Nat.add_le_add_left qw _
  obtain ⟨S,s,ss,sd,sw⟩ := CompilerCompression.ordinary compiler R q _ (n+C*n*D) (K*D) size qd qo qa
  refine ⟨S,s,ss,sd,sw.trans (?_ : _ ≤ bound n) |>.trans (cap n)⟩
  unfold DepthCompiler.ordinaryWidth bound
  gcongr

private theorem architecture_smul {W : Type} (ls : List (FixedClock W)) (z : ℂ) (ψ : Ket W) :
    fixedArchitectureAction ls (z • ψ) = z • fixedArchitectureAction ls ψ := by
  induction ls generalizing ψ with
  | nil => rfl
  | cons l ls ih =>
    have step : l.act (z • ψ) = z • l.act ψ := by
      unfold FixedClock.act
      have pre : relabel l.layout.symm (z • ψ) = z • relabel l.layout.symm ψ := rfl
      rw [pre,map_smul]
      rfl
    change fixedArchitectureAction ls (l.act (z • ψ)) = z • fixedArchitectureAction ls (l.act ψ)
    rw [step,ih]

/-- Split a deeper fixed architecture into square-root-logarithmic
chunks, preserving one common phase and charging fresh scratch per
chunk. This yields polynomial width for polynomial source depth. -/
theorem fixed_arch_universal_serial :
    ∃ P E : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (ls : List (FixedClock W)),
      let n := Fintype.card W
      let t := (n+2).log2.sqrt
      let r := ls.length ⌈/⌉ t
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        Clean q (fixedArchitectureAction ls) ∧ depth q ≤ r*144 ∧
          Fintype.card (W ⊕ R.Wire) ≤ n+r*(P*(n+4)^E) := by
  obtain ⟨P,E,build⟩ := fixed_arch_universal_sim 4
  refine ⟨P,E,fun {W} _ _ ls => ?_⟩
  let n := Fintype.card W
  let t := (n+2).log2.sqrt
  let r := ls.length ⌈/⌉ t
  let w := P*(n+4)^E
  have ht : 0 < t := Nat.sqrt_pos.2 ((Nat.le_log2 (by omega)).2 (by omega))
  have hs : t^2 ≤ (n+2).log2 := Nat.sqrt_le' _
  have short (cs : List (FixedClock W)) (h : cs.length ≤ t) :
      (cs.length+1)^2 ≤ 4*(n+2).log2 := by
    have h' : cs.length+1 ≤ 2*t := by omega
    exact (Nat.pow_le_pow_left h' 2).trans (by nlinarith only [hs])
  have walk (k : ℕ) (cs : List (FixedClock W)) (fits : cs.length ≤ k*t) :
      ∃ (R : Register) (q : Program (W ⊕ R.Wire)),
        Clean q (fixedArchitectureAction cs) ∧ depth q ≤ k*144 ∧ Fintype.card R.Wire ≤ k*w := by
    induction k generalizing cs with
    | zero =>
      have h : cs = [] := List.length_eq_zero_iff.mp (by simpa using fits)
      subst cs
      exact ⟨⟨Empty,inferInstance,inferInstance⟩,[],⟨1,by simp,fun ψ => by simp [fixedArchitectureAction]⟩,
        Nat.zero_le _,by simp⟩
    | succ k ih =>
      let a := cs.take t
      let b := cs.drop t
      have asmall : a.length ≤ t := List.length_take_le ..
      have bfits : b.length ≤ k*t := by
        rw [show b.length = cs.length-t from List.length_drop]
        rw [Nat.succ_mul] at fits
        omega
      obtain ⟨A,p,pa,pd,pw⟩ := build a (short a asmall)
      obtain ⟨B,q,qa,qd,qw⟩ := ih b bfits
      have pwork : Fintype.card A.Wire ≤ w :=
        (Nat.le_add_left _ _).trans (by simpa only [Fintype.card_sum,w,n] using pw)
      refine ⟨A.sum B,onSharedData p q,?_,?_,?_⟩
      · have act : fixedArchitectureAction cs =
            fixedArchitectureAction b ∘ fixedArchitectureAction a := by
          funext ψ
          conv_lhs => rw [← List.take_append_drop t cs]
          exact List.foldl_append ..
        rw [act]
        exact clean_onSharedData pa qa (architecture_smul b)
      · rw [onSharedData_depth,Nat.succ_mul]
        exact (Nat.add_le_add pd qd).trans_eq (Nat.add_comm ..)
      · change Fintype.card (A.Wire ⊕ B.Wire) ≤ (k+1)*w
        rw [Fintype.card_sum,Nat.succ_mul]
        exact (Nat.add_le_add pwork qw).trans_eq (Nat.add_comm ..)
  have fits : ls.length ≤ r*t := by
    simpa only [r,smul_eq_mul,mul_comm] using le_smul_ceilDiv (b := ls.length) ht
  obtain ⟨R,q,qa,qd,qw⟩ := walk r ls fits
  refine ⟨R,q,qa,qd,?_⟩
  rw [Fintype.card_sum]
  exact Nat.add_le_add_left qw _

end
end DepthReduction.Exact.Select

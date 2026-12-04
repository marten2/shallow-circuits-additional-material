module

public import DepthReduction.HadamardFree

/-! # Width of the exterior Hadamard-free Clifford factors

Expand each S phase on a binary linear form as single-wire S phases and
pair signs. Express each pair sign using S phases on two singletons and their
parity. Group the resulting phase events by word and reduce their
multiplicities modulo four before allocating the output register.
-/

@[expose] public section

namespace DepthReduction.Circuit.ExteriorClifford
open Bank CoherentWrite LinearNetwork HadamardFree

variable {A : Type*}

def allowed [DecidableEq A] : Gate A → Prop
  | .H _ | .T _ => False
  | _ => True

abbrev Word (A : Type*) := A ⊕ (A × A)

def bits : Word A → Bits A → Bool
  | .inl a, x => x a
  | .inr (a,b), x => xor (x a) (x b)

def s (b : Bool) : ℂ := if b then Complex.I else 1

def value (ws : List (Word A)) (x : Bits A) := (ws.map (fun w => s (bits w x))).prod

def cross (a b : A) : List (Word A) :=
  [.inr (a,b), .inl a,.inl a,.inl a,.inl b,.inl b,.inl b]

private theorem cross_value (a b : A) (x : Bits A) :
    value (cross a b) x = Slots.phase (x a && x b) := by
  cases ha : x a <;> cases hb : x b <;>
    norm_num [value,cross,bits,ha,hb,s,Slots.phase, ← mul_assoc,Complex.I_mul_I]

def expand : List A → List (Word A)
  | [] => []
  | a::as => .inl a :: expand as ++ as.flatMap (cross a)

private def parity (as : List A) (x : Bits A) := eval (as.map (fun a => [a])) x

private theorem parity_cons (a : A) (as : List A) (x : Bits A) :
    parity (a::as) x = xor (x a) (parity as x) := by simp [parity,eval]

private theorem cross_all (a : A) (as : List A) (x : Bits A) :
    value (as.flatMap (cross a)) x = Slots.phase (x a && parity as x) := by
  induction as with
  | nil => simp [parity,eval,value,Slots.phase]
  | cons b bs ih =>
    rw [List.flatMap_cons,show ∀ u v : List (Word A), value (u++v) x = value u x * value v x by
      simp [value],cross_value,ih,parity_cons]
    cases x a <;> cases x b <;> cases parity bs x <;> norm_num [Slots.phase]

private theorem expand_value (as : List A) (x : Bits A) : value (expand as) x = s (parity as x) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have add (u v : List (Word A)) : value (u++v) x = value u x * value v x := by simp [value]
    change value ((.inl a :: expand as) ++ as.flatMap (cross a)) x = _
    rw [add,cross_all,show value (.inl a :: expand as) x = s (x a) * value (expand as) x by rfl,ih,parity_cons]
    cases x a <;> cases parity as x <;> norm_num [s,Slots.phase,Complex.I_mul_I]

variable [DecidableEq A] [Fintype A]

noncomputable def support (e : Event A) :=
  (Finset.univ.filter (fun i => e.linear (Pi.single i 1) e.wire = 1)).toList

private theorem row_parity (e : Event A) (x : Bits A) : parity (support e) x = backward e.linear x e.wire := by
  have h : values (rows e.linear) x = backward e.linear x := by
    apply encode_inj
    rw [rows_correct,encode_backward]
  exact congrFun h e.wire

noncomputable def words (gs : List (Gate A)) := (events gs).flatMap fun e => expand (support e)

omit [Fintype A] in
private theorem events_s (gs : List (Gate A)) (h : ∀ g ∈ gs, allowed g) :
    ∀ e ∈ events gs, e.kind = .S := by
  induction gs with
  | nil => simp [events]
  | cons g gs ih =>
    have ht := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    cases g with
    | H a => exact False.elim (h (.H a) (by simp))
    | T a => exact False.elim (h (.T a) (by simp))
    | S a => simpa [events] using ht
    | cnot a b ne | fanout a b ne => exact ht

private theorem words_weight (gs : List (Gate A)) (h : ∀ g ∈ gs, allowed g) (x : Bits A) :
    value (words gs) x = weight (events gs) x := by
  have go (es : List (Event A)) (hs : ∀ e ∈ es, e.kind = .S) :
      value (es.flatMap fun e => expand (support e)) x = weight es x := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have ht := ih (fun k hk => hs k (List.mem_cons_of_mem _ hk))
      have add (u v : List (Word A)) : value (u++v) x = value u x * value v x := by simp [value]
      rw [List.flatMap_cons,add,expand_value,row_parity,ht]
      simp [weight,hs e (by simp),s,PhaseLayer.Kind.factor,PhaseLayer.Kind.root]
  exact go _ (events_s gs h)

abbrev Index (A : Type*) := Word A × Fin 3

def table (ws : List (Word A)) (i : Index A) : Poly A :=
  if i.2.val < ws.count i.1 % 4 then
    match i.1 with
    | .inl a => [[a]]
    | .inr (a,b) => [[a],[b]]
  else []

omit [Fintype A] in
theorem table_degree (ws : List (Word A)) (i : Index A) : degreeLE (table ws i) 1 := by
  rcases i with ⟨(a|⟨a,b⟩),k⟩ <;> unfold table <;> split <;> simp [degreeLE]

omit [Fintype A] in
theorem table_length (ws : List (Word A)) (i : Index A) : (table ws i).length ≤ 2 := by
  rcases i with ⟨(a|⟨a,b⟩),k⟩ <;> simp [table] <;> split <;> simp_all

theorem table_factor (ws : List (Word A)) (x : Bits A) :
    PhaseLayer.factor (fun _ => .S) (values (table ws) x) = value ws x := by
  have factor (w : Word A) (k : Fin 3) :
      PhaseLayer.Kind.factor .S (eval (table ws (w,k)) x) =
        if k.val < ws.count w % 4 then s (bits w x) else 1 := by
    cases w with
    | inl a =>
      by_cases h : k.val < ws.count (.inl a) % 4 <;>
        simp [table,h,eval,bits,s,PhaseLayer.Kind.factor,PhaseLayer.Kind.root]
      rfl
    | inr t =>
      rcases t with ⟨a,b⟩
      by_cases h : k.val < ws.count (.inr (a,b)) % 4 <;>
        simp [table,h,eval,bits,s,PhaseLayer.Kind.factor,PhaseLayer.Kind.root]
  have four (b : Bool) : s b ^ 4 = 1 := by
    cases b <;> norm_num [s,show (4:ℕ) = 2*2 by decide, pow_mul,Complex.I_sq]
  have copies (w : Word A) : (∏ k : Fin 3, PhaseLayer.Kind.factor .S (eval (table ws (w,k)) x)) =
      s (bits w x) ^ ws.count w := by
    conv_rhs => rw [← Nat.mod_add_div (ws.count w) 4, pow_add,pow_mul,four,one_pow,mul_one]
    simp only [factor,Fin.prod_univ_three]
    have bound := Nat.mod_lt (ws.count w) (by decide : 0 < 4)
    generalize he : ws.count w % 4 = v at *
    interval_cases v <;> simp <;> ring
  unfold PhaseLayer.factor value
  rw [Fintype.prod_prod_type,Finset.prod_list_map_count]
  change (∏ w : Word A, ∏ k : Fin 3, PhaseLayer.Kind.factor .S (eval (table ws (w,k)) x)) = _
  simp only [copies]
  symm
  have h := Finset.prod_subset (f := fun m => s (bits m x) ^ ws.count m) (Finset.subset_univ ws.toFinset)
    (fun i _ hi => by simp [List.count_eq_zero_of_not_mem (fun hh => hi (List.mem_toFinset.mpr hh))])
  convert! h using 2
  simp only [List.count_eq_countP,beq_eq_decide]

abbrev Work (p : Program A) :=
  let gs := p.flatMap Layer.gates
  let F := layerMap gs
  Reversible.Work (rows F.symm) (rows F) ⊕ PhaseLayer.Work (table (words gs))

noncomputable instance workEq (p : Program A) : DecidableEq (Work p) := by unfold Work; infer_instance
noncomputable instance workFinite (p : Program A) : Fintype (Work p) := by unfold Work; infer_instance

/-- Compile the linear permutation followed by all compressed output phases. -/
noncomputable def compile (p : Program A) : Program (A ⊕ Work p) :=
  let gs := p.flatMap Layer.gates
  onSharedData (LinearNetwork.compile (layerMap gs))
    (PhaseLayer.compile (table (words gs)) (fun _ => .S))

theorem exact_action (p : Program A) (h : ∀ l ∈ p, ∀ g ∈ l.gates, allowed g) (ψ : Ket A) :
    run (compile p) (cleanInput ψ) = cleanInput (run p ψ) := by
  let gs := p.flatMap Layer.gates
  have hg (g) (hg : g ∈ gs) : allowed g := by
    obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp hg
    exact h l hl g hm
  have hf (g) (hm : g ∈ gs) : HadamardFree.allowed g := by
    have hh := hg g hm
    cases g <;> simp_all [allowed,HadamardFree.allowed]
  rw [compile,onSharedData_exact _ _ _ _ (LinearNetwork.exact_action _)
    (PhaseLayer.exact_action _ _),flatten_run]
  apply congrArg cleanInput
  funext x
  rw [normal_form gs hf,table_factor,words_weight gs hg]
  rfl

private theorem phase_width (ws : List (Word A)) :
    Fintype.card (PhaseLayer.Work (table ws)) ≤ 33*(Fintype.card A+(Fintype.card A)^2) := by
  have size := (CoherentWrite.resources (table ws) 1 (table_degree ws)).2
  have len (ks : List (Index A)) : (ks.map (fun i => (table ws i).length)).sum ≤ ks.length*2 := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      have := table_length ws k
      omega
  have count := len controls
  simp only [controls,Finset.length_toList,Finset.card_univ] at count
  have size' := size.trans (Nat.mul_le_mul_right _ count)
  rw [show Fintype.card (PhaseLayer.Work (table ws)) = Fintype.card (Index A) + Fintype.card (NativeBank.Work (polynomial (table ws) controls)) by exact Fintype.card_sum ..]
  change Fintype.card (NativeBank.Work (polynomial (table ws) controls)) ≤ Fintype.card (Index A)*2*5 at size'
  have idx : Fintype.card (Index A) = (Fintype.card A+(Fintype.card A)^2)*3 := by
    simp [Index,Word,pow_two]
  rw [idx] at size' ⊢
  omega

/-- The width bound is quadratic in the number of logical wires for any
length of the supplied S/CNOT/fanout factor. -/
theorem depth_reduction (p : Program A) (h : ∀ l ∈ p, ∀ g ∈ l.gates, allowed g) :
    let n := Fintype.card A
    Clean (compile p) (run p) ∧ depth (compile p) ≤ 32 ∧
      Fintype.card (A ⊕ Work p) ≤ 35*n+43*n^2 := by
  let gs := p.flatMap Layer.gates
  let F := layerMap gs
  let ws := words gs
  refine ⟨⟨1,norm_one,fun ψ => by rw [one_smul,exact_action p h]⟩,?_,?_⟩
  · unfold compile; rw [onSharedData_depth]
    exact Nat.add_le_add (LinearNetwork.compile_depth F) (PhaseLayer.depth_bound _ _ (table_degree ws))
  · change Fintype.card (A ⊕ (Reversible.Work (rows F.symm) (rows F) ⊕ PhaseLayer.Work (table ws))) ≤ _
    simp only [Reversible.Work,Fintype.card_sum]
    have f := work_width F
    have g := work_width F.symm
    have phases := phase_width ws
    simp only [PhaseLayer.Work,Fintype.card_sum] at phases
    omega

/-- The exterior in its two-factor form, with one disjoint clock layer in
between. Each factor can be supplied as a gate list of arbitrary depth. -/
noncomputable def sandwich (p : Program A) (middle : Layer A) (q : Program A) :
    Program (A ⊕ (Work p ⊕ Work q)) :=
  onSharedData (compile p ++ parallel [middle] []) (compile q)

theorem sandwich_exact (p q : Program A) (middle : Layer A)
    (hp : ∀ l ∈ p, ∀ g ∈ l.gates, allowed g) (hq : ∀ l ∈ q, ∀ g ∈ l.gates, allowed g) :
    let n := Fintype.card A
    Clean (sandwich p middle q) (run (p ++ [middle] ++ q)) ∧
      depth (sandwich p middle q) ≤ 65 ∧
      Fintype.card (A ⊕ (Work p ⊕ Work q)) ≤ 69*n+86*n^2 := by
  have left (ψ : Ket A) :
      run (compile p ++ parallel [middle] ([] : Program (Work p))) (cleanInput ψ) =
        cleanInput (run [middle] (run p ψ)) := by
    rw [run_append,exact_action p hp,logical_action]
  obtain ⟨_,dp,wp⟩ := depth_reduction p hp
  obtain ⟨_,dq,wq⟩ := depth_reduction q hq
  refine ⟨⟨1,norm_one,fun ψ => ?_⟩,?_,?_⟩
  · rw [one_smul,sandwich,onSharedData_exact _ _ _ _ left (exact_action q hq),run_append,run_append]
  · rw [sandwich,onSharedData_depth]
    simp only [depth,parallel,List.length_append,List.map_nil,List.length_nil,List.length_cons] at *
    omega
  · simp only [Fintype.card_sum] at wp wq ⊢
    omega

end DepthReduction.Circuit.ExteriorClifford

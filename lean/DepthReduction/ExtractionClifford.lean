module

public import DepthReduction.GeneralClifford
public import DepthReduction.Pairing

/-! # Native ordered Pauli interactions and frame erasure

Each extracted axis has its own record control. Before reading the probes,
all controlled single-axis Paulis can be applied in their specified order.
On any fixed record slice the sequence implements the ordered Pauli word.
Reversing it therefore erases the entire word even on coherent transcripts.
-/

@[expose] public section

namespace DepthReduction.Circuit.ExtractionClifford
open Pairing

structure Axis (A R : Type*) where
  data : A
  port : R
  x : Bool

variable {A R : Type*} [DecidableEq A] [DecidableEq R]

def slice (φ : Ket (A ⊕ R)) (r : R → Bool) : Ket A := fun y => φ (Sum.elim y r)

def shifted (q : A) (b : Bool) (y : A → Bool) := Function.update y q (xor (y q) b)

def Axis.action (u : Axis A R) (r : R → Bool) (ψ : Ket A) : Ket A := fun y =>
  if u.x then ψ (shifted u.data (r u.port) y)
  else Slots.phase (y u.data && r u.port) * ψ y

def Axis.gates (u : Axis A R) : List (Gate (A ⊕ R)) :=
  let flip := Gate.cnot (.inr u.port) (.inl u.data) (by simp)
  if u.x then [flip] else [.H (.inl u.data),flip,.H (.inl u.data)]

private theorem had_slice (q : A) (r : R → Bool) (φ : Ket (A ⊕ R)) :
    slice ((Gate.H (.inl q)).act φ) r = (Gate.H q).act (slice φ r) := by
  funext y
  have rep (b : Bool) : Function.update (Sum.elim y r) (.inl q) b = Sum.elim (Function.update y q b) r := by
    funext j; cases j with
    | inl j => by_cases e : j=q <;> simp [e,Function.update_of_ne]
    | inr j => simp
  change Slots.H (fun b => φ (Function.update (Sum.elim y r) (.inl q) b)) (y q) =
    Slots.H (fun b => φ (Sum.elim (Function.update y q b) r)) (y q)
  simp only [rep]

private theorem cnot_slice (u : Axis A R) (r : R → Bool) (φ : Ket (A ⊕ R)) :
    slice ((Gate.cnot (.inr u.port) (.inl u.data) (by simp)).act φ) r =
      fun y => slice φ r (shifted u.data (r u.port) y) := by
  funext y; apply congrArg φ
  funext j; cases j with
  | inl i => by_cases h : i=u.data <;> simp [flipTargets,shifted,h,Function.update_of_ne]
  | inr i => simp [flipTargets]

private theorem hxh (q : A) (b : Bool) (ψ : Ket A) (y : A → Bool) :
    (Gate.H q).act (fun w => (Gate.H q).act ψ (shifted q b w)) y =
      Slots.phase (y q && b) * ψ y := by
  cases b <;> cases hb : y q <;>
    simp [Gate.act,Slots.H,shifted,Slots.phase,Function.update_idem,hb]
  all_goals first
    | rw [←hb,Function.update_eq_self]; linear_combination (2*ψ y) * Slots.scale_sq
    | rw [←hb,Function.update_eq_self]; linear_combination -(2*ψ y) * Slots.scale_sq

theorem Axis.slice_action (u : Axis A R) (r : R → Bool) (φ : Ket (A ⊕ R)) :
    slice (sweep u.gates φ) r = u.action r (slice φ r) := by
  cases h : u.x
  · simp only [gates,h,Bool.false_eq_true,ite_false,sweep_cons,sweep_nil,had_slice,cnot_slice]
    funext y; rw [hxh]; simp [action,h]
  · simp only [gates,h,ite_true,sweep_cons,sweep_nil,cnot_slice]
    funext y; simp [action,h]

omit [DecidableEq R] in
theorem Axis.twice (u : Axis A R) (r : R → Bool) (ψ : Ket A) : u.action r (u.action r ψ) = ψ := by
  funext y
  cases hx : u.x
  · cases y u.data && r u.port <;> simp_all [action,Slots.phase]
  · simp [action,hx,shifted,Function.update_idem]

def word (us : List (Axis A R)) (r : R → Bool) (ψ : Ket A) :=
  us.foldl (fun v u => u.action r v) ψ

def interactions (us : List (Axis A R)) : Program (A ⊕ R) := serial (us.flatMap Axis.gates)

omit [DecidableEq R] in
theorem word_append (us vs : List (Axis A R)) (r : R → Bool) (ψ : Ket A) :
    word (us++vs) r ψ = word vs r (word us r ψ) := List.foldl_append

theorem forward (us : List (Axis A R)) (r : R → Bool) (φ : Ket (A ⊕ R)) :
    slice (run (interactions us) φ) r = word us r (slice φ r) := by
  rw [interactions,run_serial]
  induction us generalizing φ with
  | nil => rfl
  | cons u us ih => rw [List.flatMap_cons,sweep_append,ih,Axis.slice_action]; rfl

omit [DecidableEq R] in
theorem inverse_word (us : List (Axis A R)) (r : R → Bool) (ψ : Ket A) :
    word us.reverse r (word us r ψ) = ψ := by
  induction us generalizing ψ with
  | nil => rfl
  | cons u us ih =>
    rw [List.reverse_cons,word_append]
    change u.action r (word us.reverse r (word us r (u.action r ψ))) = _
    rw [ih,Axis.twice]

/-- The same final circuit removes the ordered frame from every transcript,
without measuring any record or imposing a tensor-product input. -/
theorem restore (us : List (Axis A R)) (φ : Ket (A ⊕ R)) (target : (R → Bool) → Ket A)
    (frame : ∀ r, slice φ r = word us r (target r)) (r : R → Bool) :
    slice (run (interactions us.reverse) φ) r = target r := by
  rw [forward,frame,inverse_word]

theorem clifford (us : List (Axis A R)) : GeneralClifford.IsClifford (interactions us) := by
  intro l hl g hg i eq
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hq
  obtain rfl := List.mem_singleton.mp hg
  cases h : u.x <;> simp [Axis.gates,h,eq] at hu

/-- Output frames use the final write target that was generated for every
occurrence, including repeated input axes within one old site. -/
def terminalAxes (sites : List (OldSite A)) (basis : ℕ → A → Bool) (address : Wire → R) :
    List (Axis A R) :=
  sites.flatMap fun s => (List.finRange s.axes.length).map fun (i : Fin s.axes.length) =>
    ⟨s.axes.get i,address (.terminal s.id i),(basis s.id.bank (s.axes.get i))⟩

theorem terminal_restore (sites : List (OldSite A)) (basis : ℕ → A → Bool) (address : Wire → R)
    (φ : Ket (A ⊕ R)) (target : (R → Bool) → Ket A)
    (frame : ∀ r, slice φ r = word (terminalAxes sites basis address) r (target r)) (r : R → Bool) :
    slice (run (interactions (terminalAxes sites basis address).reverse) φ) r = target r :=
  restore _ _ _ frame r

/-- The old axis to extract in a tuple. True selects X, false selects Z. -/
def observable (q : A) (isX : Bool) (ψ : Ket A) : Ket A :=
  fun y => if isX then ψ (shifted q true y) else Slots.phase (y q) * ψ y

def siteAxes (q : Fin k → A) (isX : Fin k → Bool) (js : List (Fin k)) : List (Axis A (Fin k)) :=
  js.map fun i => ⟨q i,i,isX i⟩

private theorem action_eigen (q : A) (i : Fin k) (isX label : Bool) (ψ : Ket A)
    (eig : observable q isX ψ = Slots.phase label • ψ) (r : Fin k → Bool) :
    (Axis.mk q i isX).action r ψ = Slots.phase (label && r i) • ψ := by
  cases hi : r i
  · funext y; cases isX <;> simp [Axis.action,hi,shifted,Slots.phase]
  · funext y; simpa [Axis.action,observable,hi] using congrFun eig y

private theorem action_scale (u : Axis A (Fin k)) (r : Fin k → Bool) (c : ℂ) (ψ : Ket A) :
    u.action r (c • ψ) = c • u.action r ψ := by
  funext y; cases hx : u.x <;> simp [Axis.action,hx,mul_left_comm]

theorem site_word (q : Fin k → A) (isX e r : Fin k → Bool)
    (ψ : Ket A) (eig : ∀ i, observable (q i) (isX i) ψ = Slots.phase (e i) • ψ)
    (js : List (Fin k)) (c : ℂ) :
    word (siteAxes q isX js) r (c • ψ) =
      ((js.map fun i => Slots.phase (e i && r i)).prod*c) • ψ := by
  induction js generalizing c with
  | nil => simp [siteAxes,word]
  | cons j js ih =>
    change word (siteAxes q isX js) r ((Axis.mk (q j) j (isX j)).action r (c • ψ)) = _
    rw [action_scale,action_eigen _ _ _ _ _ (eig j),smul_smul,ih]
    simp only [List.map_cons,List.prod_cons]
    congr 1; ring

noncomputable def site (q : Fin k → A) (isX : Fin k → Bool) : Program (A ⊕ Fin k) :=
  let H := parallel ([] : Program A) [NativePauli.gates .H (fun _ : Fin k => true)]
  H ++ interactions (siteAxes q isX (List.finRange k)) ++ H

private theorem h_bit (b v : Bool) :
    Slots.H (NativePauli.localBasis b) v = Slots.phase (b && v) * Slots.scale := by
  cases b <;> cases v <;> simp [NativePauli.localBasis,Slots.H,Slots.phase]

private theorem h_all (f : Fin k → Bool → ℂ) :
    run [NativePauli.gates .H (fun _ : Fin k => true)] (NativePauli.product f) =
      NativePauli.product (fun i => Slots.H (f i)) := by
  simp only [run_singleton,NativePauli.layer_product,ite_true,NativePauli.Kind.single]

/-- On an arbitrary joint eigenvector (including within a degenerate
eigenspace), the actual H/control-P/H circuit writes the whole tuple of
eigenbits into fresh computational-basis probes and preserves the input. -/
theorem site_extract (q : Fin k → A) (isX e : Fin k → Bool)
    (ψ : Ket A) (eig : ∀ i, observable (q i) (isX i) ψ = Slots.phase (e i) • ψ) :
    run (site q isX) (tensor ψ (NativeBank.basis (fun _ : Fin k => false))) =
      tensor ψ (NativeBank.basis e) := by
  let read (e : Fin k → Bool) := NativePauli.product fun i => Slots.H (NativePauli.localBasis (e i))
  let zero := fun _ : Fin k => false
  have kernel : run (interactions (siteAxes q isX (List.finRange k))) (tensor ψ (read zero)) =
      tensor ψ (read e) := by
    funext y
    let d := y ∘ Sum.inl
    let r := y ∘ Sum.inr
    have split (f : Ket (Fin k)) : slice (tensor ψ f) r = (f r) • ψ := by
      funext x; change ψ x * f r = f r * ψ x; ring
    have eq := congrFun (forward (siteAxes q isX (List.finRange k)) r (tensor ψ (read zero))) d
    rw [split,site_word _ _ _ _ _ eig,←List.ofFn_eq_map,List.prod_ofFn] at eq
    have whole : Sum.elim d r = y := by funext i; cases i <;> rfl
    simp only [slice,whole,Pi.smul_apply,smul_eq_mul] at eq
    rw [eq]
    change (_ * read zero r) * ψ d = ψ d * read e r
    have coef : (∏ i, Slots.phase (e i && r i)) * read zero r = read e r := by
      unfold read NativePauli.product
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      simp [zero,h_bit,Slots.phase]
    rw [coef,mul_comm]
  simp only [site,run_append,NativePauli.basis_product,parallel_run,run_nil,h_all]
  change run (parallel ([] : Program A) [NativePauli.gates .H (fun _ : Fin k => true)])
    (run (interactions (siteAxes q isX (List.finRange k))) (tensor ψ (read zero))) = _
  rw [kernel,parallel_run,run_nil,h_all]
  simp only [Slots.H_twice]

/-- An earlier frame factor reverses this eigenbit precisely on a shared
wire, in the opposite basis, with a nonzero readout. -/
def toggles (q : A) (x : Bool) (u : Axis A R) (r : R → Bool) :=
  decide (q = u.data) && xor x u.x && r u.port

def offset (q : A) (x : Bool) (us : List (Axis A R)) (r : R → Bool) :=
  us.foldr (fun u d => xor (toggles q x u r) d) false

private theorem shifted_comm (p q : A) (b c : Bool) (y : A → Bool) :
    shifted p b (shifted q c y) = shifted q c (shifted p b y) := by
  funext i
  by_cases hp : i=p <;> by_cases hq : i=q <;> by_cases e : p=q <;>
    simp_all [shifted,Function.update_of_ne]
  cases b <;> cases c <;> rfl

omit [DecidableEq R] in
private theorem commute (q : A) (x : Bool) (u : Axis A R) (r : R → Bool) (ψ : Ket A) :
    observable q x (u.action r ψ) =
      Slots.phase (toggles q x u r) • u.action r (observable q x ψ) := by
  funext y
  have off (q : A) (y : A → Bool) : shifted q false y = y := by simp [shifted]
  by_cases same : q = u.data
  · subst q
    cases x <;> cases b : u.x <;> cases c : r u.port <;>
      simp [Axis.action,observable,toggles,b,c,off,Slots.phase] <;>
      cases e : y u.data <;> simp [shifted,e]
  · cases x <;> cases b : u.x <;> cases c : r u.port <;>
      simp [Axis.action,observable,toggles,b,c,off,same,Slots.phase,shifted_comm q u.data] <;>
      try simp [shifted,Function.update_of_ne same,Function.update_of_ne (Ne.symm same)]
    cases y q <;> cases y u.data <;> simp

omit [DecidableEq R] in
theorem word_scale (us : List (Axis A R)) (r : R → Bool) (c : ℂ) (ψ : Ket A) :
    word us r (c • ψ) = c • word us r ψ := by
  induction us generalizing ψ with
  | nil => rfl
  | cons u us ih =>
    change word us r (u.action r (c • ψ)) = _
    have one : u.action r (c • ψ) = c • u.action r ψ := by
      funext y; cases hx : u.x <;> simp [Axis.action,hx,mul_left_comm]
    rw [one,ih]; rfl

private theorem phase_xor (a b : Bool) : Slots.phase (xor a b) = Slots.phase a * Slots.phase b := by
  cases a <;> cases b <;> norm_num [Slots.phase]

omit [DecidableEq R] in
theorem commute_word (q : A) (x : Bool) (us : List (Axis A R)) (r : R → Bool) (ψ : Ket A) :
    observable q x (word us r ψ) = Slots.phase (offset q x us r) • word us r (observable q x ψ) := by
  induction us generalizing ψ with
  | nil => simp [word,offset,Slots.phase]
  | cons u us ih =>
    change observable q x (word us r (u.action r ψ)) = _
    rw [ih,commute,word_scale,smul_smul]
    simp [offset,phase_xor,word,mul_comm]

omit [DecidableEq R] in
/-- The circuit extracts the shifted tuple from the physical, ordered
incoming frame. Each shift is the parity of exactly the anticommuting
earlier factors selected by their actual record bits. -/
theorem framed_extract (q : Fin k → A) (isX e : Fin k → Bool) (ψ : Ket A)
    (eig : ∀ i, observable (q i) (isX i) ψ = Slots.phase (e i) • ψ)
    (us : List (Axis A R)) (r : R → Bool) :
    run (site q isX) (tensor (word us r ψ) (NativeBank.basis (fun _ : Fin k => false))) =
      tensor (word us r ψ) (NativeBank.basis (fun i => xor (offset (q i) (isX i) us r) (e i))) := by
  apply site_extract
  intro i
  rw [commute_word,eig,word_scale,smul_smul,phase_xor]

omit [DecidableEq R] in
private theorem offset_append (q : A) (x : Bool) (us vs : List (Axis A R)) (r : R → Bool) :
    offset q x (us++vs) r = xor (offset q x us r) (offset q x vs r) := by
  induction us with
  | nil => simp [offset]
  | cons u us ih =>
    change xor _ (offset q x (us++vs) r) = xor (xor _ _) _
    rw [ih,Bool.xor_assoc]
    rfl

private theorem parity_append (a b : List Bool) :
    Junction.parity (a++b) = xor (Junction.parity a) (Junction.parity b) := by
  induction a with
  | nil => simp [Junction.parity]
  | cons x xs ih => change xor x (Junction.parity (xs++b)) = xor (xor x _) _; rw [ih,Bool.xor_assoc]; rfl

omit [DecidableEq R] in
/-- The parity derived by commuting through the ordered left frame equals
the generator's explicit list of anticommuting predecessor occurrences.
The Hadamard cut records the change in the coordinate basis. -/
theorem predecessor_offset (q : A) (basis cut : A → Bool) (ls : List (OldSite A))
    (address : Wire → R) (r : R → Bool) :
    offset q (xor (basis q) (cut q)) (terminalAxes ls (fun _ => basis) address) r =
      Junction.parity ((predecessors cut ls q).map fun ⟨s,i⟩ => r (address (.terminal s.id i))) := by
  have one (s : OldSite A) (is : List (Fin s.axes.length)) :
      offset q (xor (basis q) (cut q)) (is.map fun i =>
        (⟨s.axes.get i,address (.terminal s.id i),basis (s.axes.get i)⟩ : Axis A R)) r =
      Junction.parity ((is.filter (fun i => cut q && decide (s.axes.get i = q))).map fun (i : Fin s.axes.length) =>
        r (address (.terminal s.id i))) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      change xor (toggles _ _ _ _) (offset _ _ _ _) = _
      rw [ih]
      by_cases hit : s.axes[i.val] = q
      · cases hb : basis q <;> cases hc : cut q <;> simp [hit,hb,toggles,Junction.parity]
      · simp [hit,Ne.symm hit,toggles]
  induction ls with
  | nil => rfl
  | cons s ss ih =>
    simp only [terminalAxes,List.flatMap_cons,offset_append,predecessors,List.map_append,parity_append]
    change xor _ (offset q (xor (basis q) (cut q)) (terminalAxes ss (fun _ => basis) address) r) = xor _ _
    rw [ih,one]
    simp only [List.map_map,Function.comp_def]
    rfl

/-- Product-basis vectors of a bank with some X and some Z coordinates. -/
noncomputable def eigenstate (basis y : Fin n → Bool) : Ket (Fin n) :=
  NativePauli.product fun i => if basis i then Slots.H (NativePauli.localBasis (y i)) else NativePauli.localBasis (y i)

theorem eigenstate_axis (basis y : Fin n → Bool) (q : Fin n) :
    observable q (basis q) (eigenstate basis y) = Slots.phase (y q) • eigenstate basis y := by
  funext x
  let f (i : Fin n) := if basis i then Slots.H (NativePauli.localBasis (y i)) else NativePauli.localBasis (y i)
  let z := ∏ i ∈ Finset.univ.erase q, f i (x i)
  have split (v : Fin n → Bool) : eigenstate basis y v = f q (v q) * ∏ i ∈ Finset.univ.erase q, f i (v i) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)).symm
  have rest : (∏ i ∈ Finset.univ.erase q, f i (shifted q true x i)) = z :=
    Finset.prod_congr rfl (fun i hi => by rw [shifted,Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  cases hb : basis q
  · simp only [observable,Bool.false_eq_true,ite_false,Pi.smul_apply,smul_eq_mul,split]
    change Slots.phase (x q) * (f q (x q) * z) = Slots.phase (y q) * (f q (x q) * z)
    cases hx : x q <;> cases hy : y q <;> simp [f,hb,hy,NativePauli.localBasis,Slots.phase]
  · simp only [observable,ite_true,Pi.smul_apply,smul_eq_mul,split,rest]
    change f q (shifted q true x q) * z = Slots.phase (y q) * (f q (x q) * z)
    cases hx : x q <;> cases hy : y q <;> simp [f,hb,hx,hy,shifted,h_bit,Slots.phase]

/-- The mixed-basis vectors span all input amplitudes. The inverse change
of basis is the same native Hadamard layer. -/
theorem eigenstate_span (basis : Fin n → Bool) (ψ : Ket (Fin n)) :
    ∃ c : (Fin n → Bool) → ℂ, ψ = ∑ y, c y • eigenstate basis y := by
  let H := linearRun [NativePauli.gates .H basis]
  have act (f : Fin n → Bool → ℂ) :
      H (NativePauli.product f) = NativePauli.product (fun i => if basis i then Slots.H (f i) else f i) := by
    rw [show H _ = _ from linearRun_apply _ _,run_singleton,NativePauli.layer_product]
    rfl
  have onBasis (y : Fin n → Bool) : H (NativeBank.basis y) = eigenstate basis y := by
    rw [NativePauli.basis_product,act]; rfl
  have undo (y : Fin n → Bool) : H (eigenstate basis y) = NativeBank.basis y := by
    rw [eigenstate,act,NativePauli.basis_product]
    apply congrArg NativePauli.product
    funext i
    cases basis i <;> simp [Slots.H_twice]
  have expansion (χ : Ket (Fin n)) : χ = ∑ y, χ y • NativeBank.basis y := by
    classical funext x; simp [NativeBank.basis,Finset.sum_apply,mul_ite]
  have twice : H (H ψ) = ψ := by
    conv_lhs => rw [expansion ψ]
    simp only [map_sum,map_smul,onBasis,undo]
    exact (expansion ψ).symm
  refine ⟨H ψ,?_⟩
  calc
    ψ = H (H ψ) := twice.symm
    _ = _ := by conv_lhs => rw [expansion (H ψ)]
                simp only [map_sum,map_smul,onBasis]

/-- Multiply the extracted tuple by the programmed sign before the final
native Hadamards read it in X. -/
noncomputable def signedRead (g : (Fin k → Bool) → Bool) (φ : Ket (A ⊕ Fin k)) : Ket (A ⊕ Fin k) :=
  run (parallel ([] : Program A) [NativePauli.gates .H (fun _ => true)])
    (fun x => Slots.phase (g (x ∘ Sum.inr)) * φ x)

theorem read_basis (g : (Fin k → Bool) → Bool) (v m : Fin k → Bool) (ψ : Ket A) :
    slice (signedRead g (tensor ψ (NativeBank.basis v))) m =
      ((∏ i, Slots.phase (v i && m i)) * Slots.scale^k * Slots.phase (g v)) • ψ := by
  have factor : (fun x => Slots.phase (g (x ∘ Sum.inr)) * tensor ψ (NativeBank.basis v) x) =
      tensor (Slots.phase (g v) • ψ) (NativeBank.basis v) := by
    funext x; by_cases h : x ∘ Sum.inr = v <;> simp [tensor,NativeBank.basis,h]
  rw [signedRead,factor,parallel_run,run_nil,NativePauli.basis_product,h_all]
  funext x
  change (_ * ψ x) * (∏ i, Slots.H (NativePauli.localBasis (v i)) (m i)) = _ * ψ x
  simp only [h_bit,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

omit [DecidableEq R] in
/-- The old-site sign acts on the original tuple, while the actual X
readout retains the phase of the shifted tuple. This is the native
contraction for the extraction step of a paired bank. -/
theorem site_branch (q : Fin k → A) (isX e m : Fin k → Bool) (ψ : Ket A)
    (eig : ∀ i, observable (q i) (isX i) ψ = Slots.phase (e i) • ψ)
    (us : List (Axis A R)) (r : R → Bool) (g : (Fin k → Bool) → Bool) :
    let d := fun i => offset (q i) (isX i) us r
    slice (signedRead (fun z => g (fun i => xor (z i) (d i)))
      (run (site q isX) (tensor (word us r ψ) (NativeBank.basis (fun _ : Fin k => false))))) m =
      ((∏ i, Slots.phase (xor (d i) (e i) && m i)) * Slots.scale^k * Slots.phase (g e)) • word us r ψ := by
  dsimp only
  rw [framed_extract q isX e ψ eig us r,read_basis]
  have eq (i : Fin k) : xor (xor (offset (q i) (isX i) us r) (e i)) (offset (q i) (isX i) us r) = e i := by
    cases offset (q i) (isX i) us r <;> cases e i <;> rfl
  simp only [eq]

end DepthReduction.Circuit.ExtractionClifford

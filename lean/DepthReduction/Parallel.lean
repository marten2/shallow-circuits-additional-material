module

public import DepthReduction.NativeToffoli

/-! # Executing independent native circuits in parallel -/

@[expose] public section

namespace DepthReduction.Circuit
variable {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]

def Gate.rename (e : A ↪ B) : Gate A → Gate B
  | .H q => .H (e q)
  | .S q => .S (e q)
  | .T q => .T (e q)
  | .cnot a b h => .cnot (e a) (e b) (e.injective.ne h)
  | .fanout c qs h => .fanout (e c) (qs.map e) (by simpa using h)

theorem Gate.support_rename (e : A ↪ B) (g : Gate A) :
    (g.rename e).support = g.support.map e := by
  cases g <;> simp [Gate.rename, Gate.support]

def Layer.rename (e : A ↪ B) (l : Layer A) : Layer B :=
  ⟨l.gates.map (Gate.rename e), by
    apply List.Pairwise.map _ _ l.disjoint
    intro g h dis
    simpa [Gate.support_rename] using dis⟩

def tensor (ψ : Ket A) (φ : Ket B) : Ket (A ⊕ B) :=
  fun x => ψ (x ∘ Sum.inl) * φ (x ∘ Sum.inr)

private theorem changed_word (e : A ↪ B) (c : A) (qs : Finset A) (x : B → Bool) :
    flipTargets (e c) (qs.map e) x ∘ e = flipTargets c qs (x ∘ e) := by
  funext j
  simp [flipTargets, Function.comp_apply]

private theorem gate_factor (e : A ↪ B) (g : Gate A) (ψ : Ket A) (rest : Ket B)
    (stable : ∀ (x y : B → Bool), (∀ q, q ∉ Set.range e → x q = y q) → rest x = rest y)
    (x : B → Bool) :
    (g.rename e).act (fun y => ψ (y ∘ e) * rest y) x = g.act ψ (x ∘ e) * rest x := by
  have outside (c : A) (qs : Finset A) :
      rest (flipTargets (e c) (qs.map e) x) = rest x := by
    apply stable; intro q h
    have hn : q ∉ qs.map e := by
      intro hm
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hm
      exact h ⟨u,rfl⟩
    simp [flipTargets, hn]
  cases g with
  | S q | T q => simp [Gate.rename, Gate.act, mul_assoc]
  | fanout c qs h => simp [Gate.rename, Gate.act, changed_word, outside]
  | cnot c t h =>
    simpa [Gate.rename, Gate.act] using congrArg₂ (· * ·)
      (congrArg ψ (changed_word e c {t} x)) (outside c {t})
  | H q =>
    have frozen (b : Bool) : rest (Function.update x (e q) b) = rest x := by
      apply stable; intro j hj
      exact Function.update_of_ne (by rintro rfl; exact hj ⟨q,rfl⟩) ..
    have inside (b : Bool) : Function.update x (e q) b ∘ e = Function.update (x ∘ e) q b := by
      funext j; by_cases h : j = q
      · subst j; simp
      · simp [Function.update_of_ne, h, e.injective.ne h]
    simp [Gate.rename, Gate.act, Slots.H, inside, frozen]; ring

/-- Read an amplitude function using an equivalent naming of the ambient wires. -/
def relabel (e : A ≃ B) (ψ : Ket A) : Ket B := fun x => ψ (x ∘ e)

theorem rename_gate_act (e : A ≃ B) (g : Gate A) (ψ : Ket A) :
    (g.rename e.toEmbedding).act (relabel e ψ) = relabel e (g.act ψ) := by
  funext x
  unfold relabel
  simpa only [mul_one,Equiv.coe_toEmbedding] using gate_factor e.toEmbedding g ψ (fun _ => 1) (fun _ _ _ => rfl) x

theorem rename_sweep (e : A ≃ B) (gs : List (Gate A)) (ψ : Ket A) :
    sweep (gs.map (Gate.rename e.toEmbedding)) (relabel e ψ) = relabel e (sweep gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons,sweep_cons,rename_gate_act,ih]

private theorem left_gate (g : Gate A) (ψ : Ket A) (φ : Ket B) :
    (g.rename Function.Embedding.inl).act (tensor ψ φ) = tensor (g.act ψ) φ := by
  funext x
  apply gate_factor
  intro u v same
  apply congrArg φ
  funext i
  exact same (.inr i) (by simp)

private theorem right_gate (g : Gate B) (ψ : Ket A) (φ : Ket B) :
    (g.rename Function.Embedding.inr).act (tensor ψ φ) = tensor ψ (g.act φ) := by
  funext x
  unfold tensor
  simpa [mul_comm, Function.comp_def] using
    gate_factor (Function.Embedding.inr : B ↪ A ⊕ B) g φ (fun y => ψ (y ∘ Sum.inl))
      (fun u v same => congrArg ψ (funext fun i => same (.inl i) (by simp))) x

private theorem left_sweep (gs : List (Gate A)) (ψ : Ket A) (φ : Ket B) :
    sweep (gs.map (Gate.rename Function.Embedding.inl)) (tensor ψ φ) = tensor (sweep gs ψ) φ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, sweep_cons, left_gate, ih]

private theorem right_sweep (gs : List (Gate B)) (ψ : Ket A) (φ : Ket B) :
    sweep (gs.map (Gate.rename Function.Embedding.inr)) (tensor ψ φ) = tensor ψ (sweep gs φ) := by
  induction gs generalizing φ with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, sweep_cons, right_gate, ih]

def parallelLayer (p : Layer A) (q : Layer B) : Layer (A ⊕ B) :=
  let l := p.rename (Function.Embedding.inl : A ↪ A ⊕ B)
  let r := q.rename (Function.Embedding.inr : B ↪ A ⊕ B)
  ⟨l.gates ++ r.gates, List.pairwise_append.mpr ⟨l.disjoint,r.disjoint,by
    intro g hg h hh
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hh
    simp only [Gate.support_rename, Finset.disjoint_left, Finset.mem_map]
    rintro _ ⟨a,_,rfl⟩ ⟨b,_,e⟩
    cases e⟩⟩

def idle : Layer A := ⟨[],by simp⟩

/-- Zip equal clock times, padding only the shorter circuit with idle layers. -/
def parallel : Program A → Program B → Program (A ⊕ B)
  | [], qs => qs.map (parallelLayer idle)
  | p :: ps, [] => parallelLayer p idle :: ps.map (parallelLayer · idle)
  | p :: ps, q :: qs => parallelLayer p q :: parallel ps qs

theorem parallel_depth (p : Program A) (q : Program B) :
    depth (parallel p q) = max (depth p) (depth q) := by
  induction p generalizing q with
  | nil => simp [parallel, depth]
  | cons l p ih =>
    cases q with
    | nil => simp [parallel, depth]
    | cons h q =>
      change (parallel p q).length + 1 = max (p.length + 1) (q.length + 1)
      have h := ih q
      unfold depth at h
      omega

@[simp] theorem run_nil (ψ : Ket A) : run [] ψ = ψ := rfl

theorem run_singleton (l : Layer A) (ψ : Ket A) : run [l] ψ = sweep l.gates ψ := rfl

theorem run_cons (l : Layer A) (p : Program A) (ψ : Ket A) :
    run (l::p) ψ = run p (sweep l.gates ψ) := rfl

theorem run_append (p q : Program A) (ψ : Ket A) : run (p++q) ψ = run q (run p ψ) :=
  List.foldl_append

theorem rename_run (e : A ≃ B) (p : Program A) (ψ : Ket A) :
    run (p.map (Layer.rename e.toEmbedding)) (relabel e ψ) = relabel e (run p ψ) := by
  induction p generalizing ψ with
  | nil => rfl
  | cons l p ih => simp only [List.map_cons, run_cons, Layer.rename, rename_sweep, ih]

private theorem tensor_layer (p : Layer A) (q : Layer B) (ψ : Ket A) (φ : Ket B) :
    sweep (parallelLayer p q).gates (tensor ψ φ) = tensor (sweep p.gates ψ) (sweep q.gates φ) := by
  change sweep (_ ++ _) _ = _
  simp only [sweep_append, Layer.rename, left_sweep, right_sweep]

theorem parallel_run (p : Program A) (q : Program B) (ψ : Ket A) (φ : Ket B) :
    run (parallel p q) (tensor ψ φ) = tensor (run p ψ) (run q φ) := by
  induction p generalizing q ψ φ with
  | nil =>
    induction q generalizing φ with
    | nil => rfl
    | cons h t ih => simpa only [parallel, List.map_cons, run_cons, tensor_layer, idle, sweep_nil] using ih (sweep h.gates φ)
  | cons l p ih =>
    cases q with
    | nil =>
      have tail := ih ([] : Program B) (sweep l.gates ψ) φ
      have pad (v : Program A) : parallel v ([] : Program B) = v.map (parallelLayer · idle) := by
        cases v <;> rfl
      rw [pad] at tail
      simpa only [parallel, run_cons, tensor_layer, idle, sweep_nil] using tail
    | cons h q => simp only [parallel, run_cons, tensor_layer, ih]

end DepthReduction.Circuit

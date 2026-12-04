module

public import DepthReduction.Exact.ThresholdEval

/-! # Typed Boolean threshold networks and uniform padded layouts -/

@[expose] public section

namespace DepthReduction.Exact.ThresholdLayer

noncomputable section

/-- The two bounds apply to every intermediate register and gate,
respectively. The terminal copy can place the output on any chosen ports. -/
inductive Network (width fan : ℕ) : Type → Type → Type 1
  | nil (I : Type) : Network width fan I I
  | cons {I J O : Type} [Fintype J] (clock : Layer I J)
      (size : Fintype.card J ≤ width) (limit : ∀ j, clock.arity j ≤ fan)
      (tail : Network width fan J O) : Network width fan I O

namespace Network

def apply {w f : ℕ} {I O : Type} : Network w f I O → (I → Bool) → O → Bool
  | .nil _, x => x
  | @Network.cons _ _ _ _ _ _ft l _ _ rest, x => apply rest (l.value x)

def length {w f : ℕ} {I O : Type} : Network w f I O → ℕ
  | .nil _ => 0
  | @Network.cons _ _ _ _ _ _ft _ _ _ rest => 1+length rest

def comp {w f : ℕ} {I M O : Type} :
    Network w f I M → Network w f M O → Network w f I O
  | .nil _, q => q
  | @Network.cons _ _ _ _ _ ft l s a r, q => @Network.cons _ _ _ _ _ ft l s a (comp r q)

theorem comp_apply {w f : ℕ} {I M O : Type} (p : Network w f I M)
    (q : Network w f M O) (x : I → Bool) : (p.comp q).apply x = q.apply (p.apply x) := by
  induction p with
  | nil => rfl
  | cons l _ _ _ ih => exact ih q (l.value x)

theorem comp_length {w f : ℕ} {I M O : Type} (p : Network w f I M) (q : Network w f M O) :
    (p.comp q).length = p.length+q.length := by
  induction p with
  | nil => simp [comp,length]
  | cons l _ _ _ ih => simp [comp,length,ih,Nat.add_assoc]

def widen {w f w' f' : ℕ} {I O : Type} (hw : w ≤ w') (hf : f ≤ f') :
    Network w f I O → Network w' f' I O
  | .nil _ => .nil _
  | @Network.cons _ _ _ _ _ ft l s a r => @Network.cons _ _ _ _ _ ft l (s.trans hw) (fun j => (a j).trans hf) (widen hw hf r)

@[simp] theorem widen_apply {w f w' f' : ℕ} {I O : Type} (p : Network w f I O)
    (hw : w ≤ w') (hf : f ≤ f') (x : I → Bool) : (p.widen hw hf).apply x = p.apply x := by
  induction p with
  | nil => rfl
  | cons l _ _ _ ih => exact ih (l.value x)

@[simp] theorem widen_length {w f w' f' : ℕ} {I O : Type} (p : Network w f I O)
    (hw : w ≤ w') (hf : f ≤ f') : (p.widen hw hf).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ _ _ ih => simp [widen,length,ih]

def one {w f : ℕ} {I O : Type} [Fintype O] (p : Layer I O)
    (size : Fintype.card O ≤ w) (bound : ∀ o, p.arity o ≤ f) : Network w f I O :=
  .cons p size bound (.nil _)

@[simp] theorem one_apply {w f : ℕ} {I O : Type} [Fintype O] (p : Layer I O)
    (size : Fintype.card O ≤ w) (bound : ∀ o, p.arity o ≤ f) (x : I → Bool) :
    (one p size bound).apply x = p.value x := rfl

@[simp] theorem one_length {w f : ℕ} {I O : Type} [Fintype O] (p : Layer I O)
    (size : Fintype.card O ≤ w) (bound : ∀ o, p.arity o ≤ f) :
    (one p size bound).length = 1 := rfl

/-- A row on an arbitrary list, so repeated variables have integer weights. -/
def listClock {I O : Type} (rows : O → List I) (cut : O → ℕ) (neg : O → Bool) :
    Layer I O := ⟨fun o => (rows o).length,fun o j => (rows o).get j,cut,neg⟩

theorem listClock_value {I O : Type} (rows : O → List I) (cut : O → ℕ) (neg : O → Bool)
    (x : I → Bool) (o : O) : (listClock rows cut neg).value x o =
      xor (neg o) (decide (cut o ≤ ((rows o).map (fun i => (x i).toNat)).sum)) := by
  change xor _ (decide (_ ≤ ∑ j : Fin (rows o).length, (x ((rows o).get j)).toNat)) = _
  have eq : ∀ l : List I, (∑ j : Fin l.length, (x (l.get j)).toNat) =
      (l.map (fun i => (x i).toNat)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      change (∑ j : Fin (l.length+1), (x ((i::l).get j)).toNat) = _
      rw [Fin.sum_univ_succ]
      change (x i).toNat + (∑ j : Fin l.length, (x (l.get j)).toNat) = _
      rw [ih,List.map_cons,List.sum_cons]
  rw [eq]
  rfl

def pick {I O : Type} (port : O → Option I) : Layer I O :=
  listClock (fun o => (port o).toList) (fun _ => 1) (fun _ => false)

theorem pick_value {I O : Type} (port : O → Option I) (x : I → Bool) (o : O) :
    (pick port).value x o = ((port o).map x).getD false := by
  rw [pick,listClock_value]
  cases h : port o
  · simp
  · rename_i i
    cases hx : x i <;> simp [hx]

structure Row (I : Type) where
  arity : ℕ
  source : Fin arity → I
  cutoff : ℕ
  negate : Bool

def placedRow {m : ℕ} {I O : Type} (i : I ↪ Fin m)
    (l : Layer I O) (o : O) : Row (Fin m) :=
  ⟨l.arity o,i ∘ l.source o,l.cutoff o,l.negate o⟩

def paddedRow {m : ℕ} {I O : Type} (i : I ↪ Fin m) (o : O ↪ Fin m)
    (l : Layer I O) (j : Fin m) : Row (Fin m) := by
  classical
  exact if h : ∃ b, o b = j then placedRow i l h.choose else ⟨0,Fin.elim0,1,false⟩

def padClock {m : ℕ} {I O : Type} (i : I ↪ Fin m) (o : O ↪ Fin m)
    (l : Layer I O) : Layer (Fin m) (Fin m) :=
  ⟨fun j => (paddedRow i o l j).arity,fun j => (paddedRow i o l j).source,
    fun j => (paddedRow i o l j).cutoff,fun j => (paddedRow i o l j).negate⟩

private theorem paddedRow_on {m : ℕ} {I O : Type} (i : I ↪ Fin m) (o : O ↪ Fin m)
    (p : Layer I O) (j : O) : paddedRow i o p (o j) = placedRow i p j := by
  classical
  have h : ∃ k, o k = o j := ⟨j,rfl⟩
  unfold paddedRow
  rw [dite_eq_left h,o.injective h.choose_spec]

theorem padClock_on {m : ℕ} {I O : Type} (i : I ↪ Fin m) (o : O ↪ Fin m)
    (p : Layer I O) (x : Fin m → Bool) (j : O) :
    (padClock i o p).value x (o j) = p.value (x ∘ i) j := by
  let val (r : Row (Fin m)) := xor r.negate (decide (r.cutoff ≤ WeightProbe.weight (x ∘ r.source)))
  change val (paddedRow i o p (o j)) = _
  rw [paddedRow_on]
  rfl

theorem padClock_arity {m f : ℕ} {I O : Type} (i : I ↪ Fin m) (o : O ↪ Fin m)
    (p : Layer I O) (bound : ∀ j, p.arity j ≤ f) (j : Fin m) :
    (padClock i o p).arity j ≤ f := by
  classical
  change (paddedRow i o p j).arity ≤ f
  unfold paddedRow
  split
  · exact bound _
  · exact Nat.zero_le _

/-- Lay out a typed circuit on the given ambient width. The first and
last wire embeddings are chosen by the caller. -/
theorem to_padded {m f : ℕ} {I O : Type} (p : Network m f I O) (fpos : 1 ≤ f)
    (i : I ↪ Fin m) (o : O ↪ Fin m) :
    ∃ q : List (Layer (Fin m) (Fin m)),
      q.length ≤ p.length+1 ∧ (∀ l ∈ q, ∀ j, l.arity j ≤ f) ∧
      ∀ x j, evaluate q x (o j) = p.apply (x ∘ i) j := by
  classical
  induction p with
  | nil X =>
    let idClock := pick (some : X → Option X)
    refine ⟨[padClock i o idClock],by simp [length],?_,?_⟩
    · intro l hl j
      have same : l = padClock i o idClock := List.mem_singleton.mp hl
      rw [same]
      exact padClock_arity i o idClock (fun _ => fpos) j
    · intro x j
      exact (padClock_on i o idClock x j).trans (pick_value some _ _)
  | @cons I J O _ l size limit rest ih =>
    let e : J ↪ Fin m := (Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb size)
    obtain ⟨q,hq,aq,eq⟩ := ih e o
    refine ⟨padClock i e l::q,by simp only [List.length_cons,length]; omega,?_,?_⟩
    · intro clock hm j
      rcases List.mem_cons.mp hm with rfl | hm
      · exact padClock_arity i e l limit j
      · exact aq clock hm j
    · intro x j
      change evaluate q ((padClock i e l).value x) (o j) = rest.apply (l.value (x ∘ i)) j
      rw [eq]
      exact congrArg (fun z => rest.apply z j) (funext (padClock_on i e l x))

private def upperCuts {I O : Type} (rows : O → List I) (q : ℕ) :
    Layer I (O × (Fin (q+2) × Bool)) :=
  listClock (fun o => rows o.1) (fun o => o.2.1.val) (fun o => o.2.2)

private def exactCounts (O : Type) (q : ℕ) :
    Layer (O × (Fin (q+2) × Bool)) (O × Fin (q+1)) :=
  listClock (fun o => [(o.1,(Fin.castLE (by omega) o.2,false)),(o.1,(o.2.succ,true))])
    (fun _ => 2) (fun _ => false)

private theorem exactCounts_value {I O : Type} (rows : O → List I) (q : ℕ)
    (x : I → Bool) (o : O × Fin (q+1)) :
    (exactCounts O q).value ((upperCuts rows q).value x) o =
      decide (((rows o.1).map (fun i => (x i).toNat)).sum = o.2.val) := by
  rw [exactCounts,listClock_value]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero, Bool.false_xor]
  simp only [upperCuts,listClock_value,Fin.val_castLE,Fin.val_succ,Bool.false_xor,Bool.true_xor]
  generalize ((rows o.1).map (fun i => (x i).toNat)).sum = z
  by_cases a : o.2.val ≤ z <;> by_cases b : o.2.val+1 ≤ z <;> simp [a,b] <;> omega

private def readTable {O : Type} (q : ℕ) (table : O → ℕ → Bool) :
    Layer (O × Fin (q+1)) O :=
  listClock
    (fun o => ((List.finRange (q+1)).filter (fun i => table o i.val)).map (o, ·))
    (fun _ => 1) (fun _ => false)

private theorem readTable_value {O : Type} (q : ℕ) (table : O → ℕ → Bool) (o : O)
    (v : ℕ) (hv : v ≤ q) :
    (readTable q table).value (fun a => decide (v = a.2.val)) o = table o v := by
  rw [readTable,listClock_value]
  let k : Fin (q+1) := ⟨v,by omega⟩
  let l := (List.finRange (q+1)).filter (fun i => table o i.val)
  simp only [Bool.false_xor,List.map_map,Function.comp_def]
  change decide (1 ≤ (l.map (fun i => (decide (v = i.val)).toNat)).sum) = table o v
  have nd : l.Nodup := (List.nodup_finRange _).filter _
  let K : Finset (Fin (q+1)) := ⟨l,nd⟩
  let f (i : Fin (q+1)) := (decide (v = i.val)).toNat
  have perm : K.toList.Perm l :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) nd).2 (fun i => by
      rw [Finset.mem_toList]
      rfl)
  have card : (l.map f).sum = ∑ i ∈ K, f i :=
    ((perm.map f).sum_eq).symm.trans (Finset.sum_map_toList K f)
  rw [card]
  have indic (i : Fin (q+1)) : (decide (v = i.val)).toNat = if i = k then 1 else 0 := by
    have eq : v = i.val ↔ i = k := ⟨fun h => Fin.ext h.symm,fun h => by rw [h]⟩
    by_cases h : i = k <;> simp [h,eq,k]
  simp only [f,indic,Finset.sum_ite_eq']
  have mem : k ∈ (⟨l,nd⟩ : Finset (Fin (q+1))) ↔ table o v = true := by
    change k ∈ l ↔ _
    simp [l,List.mem_finRange,k]
  cases h : table o v with
  | false => rw [ite_eq_right (fun hit => Bool.noConfusion (h.symm.trans (mem.mp hit)))]; rfl
  | true => rw [ite_eq_left (mem.mpr h)]; rfl

/-- Look up an arbitrary small table from replicated input bits. The
description counts every replicated port in the fan-in bound. -/
theorem table_network {I O : Type} [Fintype O] (rows : O → List I)
    (q : ℕ) (table : O → ℕ → Bool) (cap : ∀ o, (rows o).length ≤ q) :
    ∃ p : Network (Fintype.card O*(2*(q+2))) (q+2) I O,
      p.length = 3 ∧ ∀ x o, p.apply x o = table o (((rows o).map (fun i => (x i).toNat)).sum) := by
  let w := Fintype.card O*(2*(q+2))
  have cutSize : Fintype.card (O × (Fin (q+2) × Bool)) ≤ w := by
    simp [w,Fintype.card_prod,Nat.mul_comm (q+2) 2]
  have countSize : Fintype.card (O × Fin (q+1)) ≤ w := by
    simp only [Fintype.card_prod,Fintype.card_fin,w]
    exact Nat.mul_le_mul_left _ (by omega)
  have outSize : Fintype.card O ≤ w := by
    exact (Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ (by omega))
  have arityRead : ∀ o, (readTable q table).arity o ≤ q+2 := by
    intro o
    change (((List.finRange (q+1)).filter (fun i => table o i.val)).map (o, ·)).length ≤ q+2
    rw [List.length_map]
    exact (List.length_filter_le ..).trans (by simp)
  let p := Network.cons (upperCuts rows q) cutSize (fun o => (cap o.1).trans (by omega))
    (Network.cons (exactCounts O q) countSize (fun _ => by change 2 ≤ q+2; omega)
      (Network.one (readTable q table) outSize arityRead))
  refine ⟨p,rfl,fun x o => ?_⟩
  have hit (o : O) : ((rows o).map (fun i => (x i).toNat)).sum ≤ q := by
    have all (l : List I) : ((l.map (fun i => (x i).toNat)).sum) ≤ l.length := by
      induction l with
      | nil => simp
      | cons j l ih =>
        have hj : (x j).toNat ≤ 1 := by cases x j <;> decide
        exact (Nat.add_le_add hj ih).trans_eq (Nat.add_comm 1 _)
    exact (all _).trans (cap o)
  change (readTable q table).value _ o = _
  have weights (a : O × Fin (q+1)) :
      (exactCounts O q).value ((upperCuts rows q).value x) a =
        decide (((rows a.1).map (fun i => (x i).toNat)).sum = a.2.val) :=
    exactCounts_value rows q x a
  rw [show (exactCounts O q).value ((upperCuts rows q).value x) = _ from funext weights]
  let z := ((rows o).map (fun i => (x i).toNat)).sum
  have ans := readTable_value q table o z (hit o)
  rw [readTable,listClock_value] at ans ⊢
  simpa only [List.map_map,Function.comp_def,z] using ans

def layerPair {I J O P : Type} (p : Layer I O) (q : Layer J P) : Layer (I ⊕ J) (O ⊕ P) where
  arity := Sum.elim p.arity q.arity
  source
    | .inl i, j => .inl (p.source i j)
    | .inr i, j => .inr (q.source i j)
  cutoff := Sum.elim p.cutoff q.cutoff
  negate := Sum.elim p.negate q.negate

theorem layerPair_value {I J O P : Type} (p : Layer I O) (q : Layer J P)
    (x : I ⊕ J → Bool) :
    (layerPair p q).value x = Sum.elim (p.value (x ∘ Sum.inl)) (q.value (x ∘ Sum.inr)) := by
  funext o
  cases o <;> rfl

def keepRight {I O : Type} {w f : ℕ} (J : Type) [Fintype J] (oneF : 1 ≤ f) :
    Network w f I O → Network (w+Fintype.card J) f (I ⊕ J) (O ⊕ J)
  | .nil _ => .nil _
  | @Network.cons _ _ _ _ _ ft l s limit tail =>
    .cons (layerPair l (pick some)) (by rw [Fintype.card_sum]; exact Nat.add_le_add_right s _)
      (fun j => by rcases j with j|j; exact limit j; exact oneF)
      (keepRight J oneF tail)

def keepLeft {I O : Type} {w f : ℕ} (J : Type) [Fintype J] (oneF : 1 ≤ f) :
    Network w f I O → Network (Fintype.card J+w) f (J ⊕ I) (J ⊕ O)
  | .nil _ => .nil _
  | @Network.cons _ _ _ _ _ ft l s limit tail =>
    .cons (layerPair (pick some) l) (by rw [Fintype.card_sum]; exact Nat.add_le_add_left s _)
      (fun j => by rcases j with j|j; exact oneF; exact limit j)
      (keepLeft J oneF tail)

@[simp] theorem keepRight_length {I J O : Type} [Fintype J] {w f : ℕ} (p : Network w f I O)
    (fpos : 1 ≤ f) : (p.keepRight J fpos).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ _ _ ih => simp only [keepRight,length,ih]

@[simp] theorem keepLeft_length {I J O : Type} [Fintype J] {w f : ℕ} (p : Network w f I O)
    (fpos : 1 ≤ f) : (p.keepLeft J fpos).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ _ _ ih => simp only [keepLeft,length,ih]

@[simp] theorem keepRight_apply {I J O : Type} [Fintype J] {w f : ℕ} (p : Network w f I O)
    (fpos : 1 ≤ f) (x : I ⊕ J → Bool) :
    (p.keepRight J fpos).apply x = Sum.elim (p.apply (x ∘ Sum.inl)) (x ∘ Sum.inr) := by
  induction p with
  | nil => funext o; cases o <;> rfl
  | cons l s a t ih =>
    simp only [keepRight,apply,ih,layerPair_value]
    have copy (x' : J → Bool) : (pick (some : J → Option J)).value x' = x' :=
      funext (fun o => pick_value some x' o)
    rw [copy]
    rfl

@[simp] theorem keepLeft_apply {I J O : Type} [Fintype J] {w f : ℕ} (p : Network w f I O)
    (fpos : 1 ≤ f) (x : J ⊕ I → Bool) :
    (p.keepLeft J fpos).apply x = Sum.elim (x ∘ Sum.inl) (p.apply (x ∘ Sum.inr)) := by
  induction p with
  | nil => funext o; cases o <;> rfl
  | cons l s a t ih =>
    simp only [keepLeft,apply,ih,layerPair_value]
    have copy (x' : J → Bool) : (pick (some : J → Option J)).value x' = x' :=
      funext (fun o => pick_value some x' o)
    rw [copy]
    rfl

/-- Two circuits on disjoint words can retain one another's inputs and
outputs. Their register budgets add, and the shared fan-in stays fixed. -/
def both {I J O P : Type} [Fintype J] [Fintype O] {w w' f : ℕ}
    (p : Network w f I O) (q : Network w' f J P) (hj : Fintype.card J ≤ w')
    (ho : Fintype.card O ≤ w) (fpos : 1 ≤ f) :
    Network (w+w') f (I ⊕ J) (O ⊕ P) :=
  ((p.keepRight J fpos).widen (Nat.add_le_add_left hj _) le_rfl).comp
    ((q.keepLeft O fpos).widen (Nat.add_le_add_right ho _) le_rfl)

@[simp] theorem both_length {I J O P : Type} [Fintype J] [Fintype O] {w w' f : ℕ}
    (p : Network w f I O) (q : Network w' f J P) (hj : Fintype.card J ≤ w')
    (ho : Fintype.card O ≤ w) (fpos : 1 ≤ f) :
    (both p q hj ho fpos).length = p.length+q.length := by
  simp [both,comp_length]

@[simp] theorem both_apply {I J O P : Type} [Fintype J] [Fintype O] {w w' f : ℕ}
    (p : Network w f I O) (q : Network w' f J P) (hj : Fintype.card J ≤ w')
    (ho : Fintype.card O ≤ w) (fpos : 1 ≤ f) (x : I ⊕ J → Bool) :
    (both p q hj ho fpos).apply x = Sum.elim (p.apply (x ∘ Sum.inl)) (q.apply (x ∘ Sum.inr)) := by
  simp only [both,comp_apply,widen_apply,keepLeft_apply,keepRight_apply]
  rfl


def Implements {I O : Type} (f : (I → Bool) → O → Bool) (d w a : ℕ) : Prop :=
  ∃ p : Network w a I O, p.length ≤ d ∧ ∀ x, p.apply x = f x

theorem Implements.mono {I O : Type} {f : (I → Bool) → O → Bool} {d w a d' w' a' : ℕ}
    (hf : Implements f d w a) (hd : d ≤ d') (hw : w ≤ w') (ha : a ≤ a') :
    Implements f d' w' a' := by
  obtain ⟨p,l,h⟩ := hf
  exact ⟨p.widen hw ha,(widen_length ..).trans_le (l.trans hd),fun x => (widen_apply ..).trans (h x)⟩

theorem Implements.comp {I J K : Type} {f : (I → Bool) → J → Bool} {g : (J → Bool) → K → Bool}
    {d w a e v b : ℕ} (hf : Implements f d w a) (hg : Implements g e v b) :
    Implements (g ∘ f) (d+e) (w+v) (max a b) := by
  obtain ⟨p,l,hp⟩ := hf
  obtain ⟨q,r,hq⟩ := hg
  let p' := p.widen (Nat.le_add_right w v) (le_max_left a b)
  let q' := q.widen (Nat.le_add_left v w) (le_max_right a b)
  refine ⟨p'.comp q',?_,?_⟩
  · simp only [p',q',comp_length,widen_length]
    exact Nat.add_le_add l r
  · intro x
    simp only [p',q',comp_apply,widen_apply,hp,hq,Function.comp_apply]

theorem Implements.both {I J O P : Type} [Fintype J] [Fintype O]
    {f : (I → Bool) → O → Bool} {g : (J → Bool) → P → Bool}
    {d w a e v b : ℕ} (hf : Implements f d w a) (hg : Implements g e v b) :
    Implements (fun x => Sum.elim (f (x ∘ Sum.inl)) (g (x ∘ Sum.inr))) (d+e)
      (w+Fintype.card O+(v+Fintype.card J)) (max 1 (max a b)) := by
  obtain ⟨p,l,hp⟩ := hf
  obtain ⟨q,r,hq⟩ := hg
  let p' : Network (w+Fintype.card O) (max 1 (max a b)) I O :=
    p.widen (Nat.le_add_right _ _) ((le_max_left a b).trans (le_max_right 1 (max a b)))
  let q' : Network (v+Fintype.card J) (max 1 (max a b)) J P :=
    q.widen (Nat.le_add_right _ _) ((le_max_right a b).trans (le_max_right 1 (max a b)))
  refine ⟨Network.both p' q' (Nat.le_add_left _ _) (Nat.le_add_left _ _) (le_max_left ..),?_,?_⟩
  · simp only [p',q',both_length,widen_length]
    exact Nat.add_le_add l r
  · intro x
    simp only [p',q',both_apply,widen_apply,hp,hq]

theorem Implements.stage {I O : Type} [Fintype O] (l : Layer I O) (a : ℕ) (bound : ∀ o, l.arity o ≤ a) :
    Implements l.value 1 (Fintype.card O) a :=
  ⟨one l le_rfl bound,le_rfl,one_apply l _ _⟩

theorem Implements.wire {I O : Type} [Fintype O] (port : O → Option I) :
    Implements (fun x o => ((port o).map x).getD false) 1 (Fintype.card O) 1 := by
  have proof := Implements.stage (pick port) 1 (fun o => by
    change (port o).toList.length ≤ 1
    cases port o <;> simp)
  exact (congrArg (fun f => Implements f 1 (Fintype.card O) 1)
    (funext fun x => funext (pick_value port x))) ▸ proof


end Network
end
end DepthReduction.Exact.ThresholdLayer

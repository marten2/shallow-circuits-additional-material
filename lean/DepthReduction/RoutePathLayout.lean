module

public import DepthReduction.RoutePathSum
public import DepthReduction.ProbeFamily

/-! # Physical addresses of the simultaneous route path sum -/

@[expose] public section
namespace DepthReduction.ProbeProgram.RoutePath
open Circuit NativeBank Seed.Native Pairing SiteCompiler Preparation Links
open Slots (phase scale)
noncomputable section

def rail (a : Both n) (b : Bool) : Word n := if b then a.2 else a.1

def group (w : Port k → Bool) : Both (k+1) := (fun j => w (false,j),fun j => w (true,j))

@[simp] theorem rail_group (w : Port k → Bool) (b : Bool) (i : Fin (k+1)) : rail (group w) b i = w (b,i) := by
  cases b <;> rfl

def pack (k : ℕ) : Both (k+1) × Trail k (k+1) ≃ (Space k → Bool) where
  toFun := fun ⟨a,h⟩ q => match q with
    | .inl (b,i) => rail a b i
    | .inr (.inl (t,b,i)) => rail (h t).1 b i
    | .inr (.inr (t,b,i)) => rail (h t).2 b i
  invFun := fun z => (group (z ∘ Sum.inl), fun t =>
    (group (fun p => z (.inr (.inl (t,p)))),group (fun p => z (.inr (.inr (t,p))))))
  left_inv := by rintro ⟨⟨a,b⟩,h⟩; rfl
  right_inv := by intro z; funext q; rcases q with ⟨(_|_),i⟩|⟨t,(_|_),i⟩|⟨t,(_|_),i⟩ <;> rfl

def inPort (i : Fin (k+1)) (p : Port k) : Space k :=
  Fin.cases (.inl p) (fun t => .inr (.inr (t,p))) i

theorem name_inPort (id : Id) (i : Fin (k+1)) (p : Port k) : name id k (inPort i p) = inputName id k i.val p := by
  induction i using Fin.cases <;> rfl

theorem pack_inPort (a : Both (k+1)) (h : Trail k (k+1)) (i : Fin (k+1)) (b : Bool) (j : Fin (k+1)) :
    pack k (a,h) (inPort i (b,j)) = rail (first a h i) b j := by induction i using Fin.cases <;> rfl

def linkWord (z : Space k → Bool) : ℂ :=
  scale^(2*Count k) * ∏ i : Link k, phase (z (.inr (.inl i)) && z (.inr (.inr i)))

theorem links_factor (ab : Bool → Bool) (z : Space k → Bool) :
    Links.factor k ab z = basis (Links.live ab) (z ∘ Sum.inl) * linkWord z := rfl

theorem link_packed (a : Both (k+1)) (h : Trail k (k+1)) :
    linkWord (pack k (a,h)) =
    ∏ i, Kernel.link (h i).1.1 (h i).2.1 * Kernel.link (h i).1.2 (h i).2.2 := by
  have sum (f : Bool → ℂ) : ∏ b, f b = f false * f true := by simp [mul_comm]
  have norm : 2*Count k = 2*(k+1)*k + 2*(k+1)*k := by
    change 2*Fintype.card (Fin k × (Bool × Fin (k+1))) = _
    simp; ring
  simp only [linkWord,Fintype.prod_prod_type,Kernel.link,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul,norm,pow_add,character,sum]
  simp only [pack,Equiv.coe_fn_mk,rail,ite_true,ite_false,Bool.false_eq_true]
  ring

private theorem phEdges (es : List (α × α)) (f : α → Bool) :
    phase (PreparationGraph.bit es f) = (es.map fun e => phase (f e.1 && f e.2)).prod := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change phase (xor (f e.1 && f e.2) (PreparationGraph.bit es f)) = phase _ * (es.map fun d => phase (f d.1 && f d.2)).prod
    rw [←ih]
    cases f e.1 && f e.2 <;> cases PreparationGraph.bit es f <;> norm_num [phase]

private theorem rangeProd (n : ℕ) (f : ℕ → ℂ) : ((List.range n).map f).prod = ∏ i : Fin n, f i.val := by
  rw [←List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp

private theorem hopIndex (k : ℕ) (v : Wire → Bool) (stamp : Wire × Hop Wire) (b : Bool) (i : Fin (k+1)) :
    ((physicalHop k v b stamp).matchRail i).val = if v stamp.1 then (i.val+1)%(k+1) else i.val := by
  cases h : v stamp.1 <;> simp only [physicalHop,h,ite_true,Bool.false_eq_true,ite_false,Equiv.refl_apply]
  rw [finRotate_apply,Fin.val_add]
  simp [Nat.add_mod_mod]

private theorem hop_phase (k : ℕ) (v z : Wire → Bool) (st : Wire × Hop Wire) (a u : Both (k+1))
    (ha : ∀ b (j : Fin (k+1)), z (st.2.incoming b j) = rail a b j)
    (hu : ∀ b (j : Fin (k+1)), z (st.2.outgoing b j) = rail u b j) :
    phase (PreparationGraph.bit (hopEdges st.2 (k+1) (v st.1)) z) =
      Kernel.matching (physicalHop k v false st).matchRail a.1 u.1 *
      Kernel.matching (physicalHop k v true st).matchRail a.2 u.2 := by
  have row (b : Bool) :
      ((List.range (k+1)).map fun j => phase (z (st.2.incoming b j) &&
        z (st.2.outgoing b (if v st.1 then (j+1)%(k+1) else j)))).prod =
        Kernel.matching (physicalHop k v b st).matchRail (rail a b) (rail u b) := by
    rw [rangeProd,Kernel.matching]
    conv_rhs => rw [←(physicalHop k v b st).matchRail.prod_comp (fun i => phase (rail a b ((physicalHop k v b st).matchRail.symm i) && rail u b i))]
    apply Finset.prod_congr rfl; intro i _
    rw [ha,←hopIndex k v st b i,hu,Equiv.symm_apply_apply]
  rw [phEdges]
  simpa [hopEdges,List.map_map,Function.comp_def,rail] using congrArg₂ (· * ·) (row false) (row true)

variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls : List (OldSite A)) (s : OldSite A)
    (sub : List (Fin s.axes.length)) (sw : ℕ) (j : Fin ((right cut ls s).terms sub).length)

abbrev R := emitted cut ls s sub sw j
abbrev rid := header cut ls s sub sw j

theorem stamp_name (t : Fin (R cut ls s sub sw j).program.length) :
    ((R cut ls s sub sw j).program.get t).2 = (right cut ls s).station sub sw j t.val := by
  change (((((right cut ls s).terms sub)[j]).zipIdx.map
    (fun (x : Wire × ℕ) => (x.1,(right cut ls s).station sub sw j x.2)))[t.val]).2 = _
  simp only [List.getElem_map,List.getElem_zipIdx,Nat.zero_add]

theorem inName (t : Fin (R cut ls s sub sw j).program.length) (b : Bool) (i : Fin ((R cut ls s sub sw j).program.length+1)) :
    ((R cut ls s sub sw j).program.get t).2.incoming b i =
      name (rid cut ls s sub sw j) _ (inPort t.castSucc (b,i)) := by
  rw [stamp_name,name_inPort]
  simp [inputName,t.isLt,rid,header,right]

theorem outName (t : Fin (R cut ls s sub sw j).program.length) (b : Bool) (i : Fin ((R cut ls s sub sw j).program.length+1)) :
    ((R cut ls s sub sw j).program.get t).2.outgoing b i =
      name (rid cut ls s sub sw j) _ (.inr (.inl (t,b,i))) := by rw [stamp_name]; rfl

theorem exitName (b : Bool) (i : Fin ((R cut ls s sub sw j).program.length+1)) :
    (R cut ls s sub sw j).exits b i =
      name (rid cut ls s sub sw j) _ (inPort (Fin.last _) (b,i)) := by
  rw [name_inPort]; simp [inputName]; rfl

/-- Every edge of either selected matching and the accepting exit CZ lies
on the same concrete route's local address map. -/
theorem route_edges_named (v : Wire → Bool) (e : Wire × Wire)
    (he : e ∈ Adaptive.routeEdges (R cut ls s sub sw j) v) :
    e.1 ∈ Set.range (name (rid cut ls s sub sw j) (R cut ls s sub sw j).program.length) ∧
    e.2 ∈ Set.range (name (rid cut ls s sub sw j) (R cut ls s sub sw j).program.length) := by
  let r := R cut ls s sub sw j
  let k := r.program.length
  rcases List.mem_append.mp he with hh|hh
  · obtain ⟨stamp,ht,hh⟩ := List.mem_flatMap.mp hh
    obtain ⟨t,rfl⟩ := List.get_of_mem ht
    obtain ⟨b,_,hh⟩ := List.mem_flatMap.mp hh
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    let i : Fin (k+1) := ⟨x,List.mem_range.mp hx⟩
    let g := (physicalHop k v b (r.program.get t)).matchRail
    exact ⟨⟨_,(inName cut ls s sub sw j t b i).symm⟩,
      ⟨_,(outName cut ls s sub sw j t b (g i)).symm.trans (congrArg ((r.program.get t).2.outgoing b) (hopIndex k v _ b i))⟩⟩
  · obtain rfl := List.mem_singleton.mp hh
    exact ⟨⟨_,(exitName cut ls s sub sw j false (Fin.last k)).symm⟩,
      ⟨_,(exitName cut ls s sub sw j true (Fin.last k)).symm⟩⟩

private theorem flatPhase (ts : List β) (edges : β → List (Wire × Wire)) (z : Wire → Bool) :
    phase (PreparationGraph.bit (ts.flatMap edges) z) = ∏ i : Fin ts.length, phase (PreparationGraph.bit (edges (ts.get i)) z) := by
  rw [←List.prod_ofFn]
  have listEq : List.ofFn (fun i : Fin ts.length => phase (PreparationGraph.bit (edges (ts.get i)) z)) =
      ts.map (fun s => phase (PreparationGraph.bit (edges s) z)) := by
    change List.ofFn ((fun a => phase (PreparationGraph.bit (edges a) z)) ∘ ts.get) = _
    rw [←List.map_ofFn,List.ofFn_get]
  rw [listEq]
  clear listEq
  induction ts with
  | nil => rfl
  | cons s ts ih =>
    rw [List.flatMap_cons,PreparationGraph.bit_append,List.map_cons,List.prod_cons,←ih]
    cases PreparationGraph.bit (edges s) z <;> cases PreparationGraph.bit (ts.flatMap edges) z <;> norm_num [phase]

theorem graph_packed (v z : Wire → Bool) (a : Both ((R cut ls s sub sw j).program.length+1))
    (h : Trail (R cut ls s sub sw j).program.length ((R cut ls s sub sw j).program.length+1))
    (assigned : ∀ p, z (name (rid cut ls s sub sw j) _ p) = pack _ (a,h) p) :
    let r := R cut ls s sub sw j
    let k := r.program.length
    let pair (t : Fin k) (b : Bool) := Kernel.matching (physicalHop k v b (r.program.get t)).matchRail
      (rail (first a h t.castSucc) b) (rail (h t).1 b)
    phase (PreparationGraph.bit (Adaptive.routeEdges r v) z) =
      (∏ t, pair t false * pair t true) *
        phase ((first a h (Fin.last k)).1 (Fin.last k) && (first a h (Fin.last k)).2 (Fin.last k)) := by
  intro r k pair
  have xorPhase (x y : Bool) : phase (xor x y) = phase x * phase y := by cases x <;> cases y <;> norm_num [phase]
  rw [Adaptive.routeEdges,PreparationGraph.bit_append,xorPhase,flatPhase]
  congr 1
  · apply Finset.prod_congr rfl; intro t _
    apply hop_phase
    · intro b i
      rw [inName,assigned,pack_inPort]
    · intro b i
      rw [outName,assigned]; rfl
  · change phase (xor (z (r.exits false (Fin.last k).val) && z (r.exits true (Fin.last k).val)) false) = _
    rw [Bool.xor_false,exitName,exitName,assigned,assigned,pack_inPort,pack_inPort]
    rfl

def walsh (a b : Word n) := scale^n * character a b

private theorem bundle (a : Both n) (f : Bool → Word n) :
    (∏ p : Bool × Fin n, scale * phase (rail a p.1 p.2 && f p.1 p.2)) =
      walsh a.1 (f false) * walsh a.2 (f true) := by
  rw [Fintype.prod_prod_type]
  simp [walsh,character,rail,Finset.prod_mul_distrib,mul_comm]; ring

private theorem decode (v : Bool) : Native.value (if v then 1 else 0) = v := by cases v <;> decide

private theorem read_eq (h : ProbeAmplitude.Hop (Fin n)) (a u : Word n) :
    Kernel.readout (Native.word h.z) (Native.word h.x) a u =
      walsh a (Native.word h.z) * walsh u (Native.word h.x) := by
  rw [Kernel.readout,walsh,walsh,two_mul,pow_add]; ring

theorem coefficient_packed (v : Wire → Bool) (a : Both ((R cut ls s sub sw j).program.length+1))
    (h : Trail (R cut ls s sub sw j).program.length ((R cut ls s sub sw j).program.length+1)) :
    let r := R cut ls s sub sw j
    let k := r.program.length
    let hx (t : Fin k) b := physicalHop k v b (r.program.get t)
    let row (t : Fin k) b := Kernel.readout (Native.word (hx t b).z) (Native.word (hx t b).x)
      (rail (first a h t.castSucc) b) (rail (h t).1 b)
    SlotSupport.coefficient (pack k (a,h)) (v ∘ name (rid cut ls s sub sw j) k) =
      (∏ t, row t false * row t true) *
      (walsh (first a h (Fin.last k)).1 (Native.word (r.exitWord v false)) *
        walsh (first a h (Fin.last k)).2 (Native.word (r.exitWord v true))) := by
  intro r k hx row
  let z := pack k (a,h)
  let id := rid cut ls s sub sw j
  let bit (q : Space k) := scale * phase (z q && v (name id k q))
  let inc (t : Fin (k+1)) := ∏ p : Port k, bit (inPort t p)
  let out (t : Fin k) := ∏ p : Port k, bit (.inr (.inl (t,p)))
  have split (f : Link k → ℂ) : ∏ i, f i = ∏ t : Fin k, ∏ p : Port k, f (t,p) := Fintype.prod_prod_type _
  have all : SlotSupport.coefficient z (v ∘ name id k) = (∏ t : Fin k, inc t.castSucc * out t) * inc (Fin.last k) := by
    change (∏ q : Space k, bit q) = _
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type,split,split]
    conv_rhs => rw [Finset.prod_mul_distrib]
    have balance := (Fin.prod_univ_succ inc).symm.trans (Fin.prod_univ_castSucc inc)
    change inc 0 * ((∏ t, out t) * ∏ t : Fin k, inc t.succ) = _
    calc
      _ = (inc 0 * ∏ t : Fin k, inc t.succ) * ∏ t, out t := by ring
      _ = _ := by rw [balance]; ring
  have incRows (t : Fin (k+1)) :
      inc t = walsh (first a h t).1 (fun i => v (name id k (inPort t (false,i)))) *
        walsh (first a h t).2 (fun i => v (name id k (inPort t (true,i)))) := by
    refine Eq.trans ?_ (bundle (first a h t) (fun b i => v (name id k (inPort t (b,i)))))
    apply Finset.prod_congr rfl; rintro ⟨b,i⟩ _
    simp only [bit,z,pack_inPort]
  have outRows (t : Fin k) :
      out t = walsh (h t).1.1 (fun i => v (name id k (.inr (.inl (t,false,i))))) *
        walsh (h t).1.2 (fun i => v (name id k (.inr (.inl (t,true,i))))) := by
    exact bundle _ (fun b i => v (name id k (.inr (.inl (t,b,i)))))
  have atIn (t : Fin k) (b : Bool) : (fun i => v (name id k (inPort t.castSucc (b,i)))) = Native.word (hx t b).z := by
    funext i; rw [←inName]; exact (decode _).symm
  have atOut (t : Fin k) (b : Bool) : (fun i => v (name id k (.inr (.inl (t,b,i))))) = Native.word (hx t b).x := by
    funext i; rw [←outName]; exact (decode _).symm
  have atExit (b : Bool) : (fun i => v (name id k (inPort (Fin.last k) (b,i)))) = Native.word (r.exitWord v b) := by
    funext i; rw [←exitName]; exact (decode _).symm
  rw [all,incRows,atExit,atExit]
  congr 1; apply Finset.prod_congr rfl; intro t _
  rw [incRows,outRows,atIn,atIn,atOut,atOut]
  simp only [row,read_eq,rail,ite_true,ite_false,Bool.false_eq_true]
  ring

/-- A raw site assignment may give arbitrary values to wires elsewhere.
Only the actual input, link and exit ports enter the emitted route row. -/
theorem path_column (v : Wire → Bool) (w : Port (R cut ls s sub sw j).program.length → Bool)
    (localWord : (Space (R cut ls s sub sw j).program.length → Bool) → Wire → Bool)
    (assigned : ∀ z p, localWord z (name (rid cut ls s sub sw j) _ p) = z p) :
    let r := R cut ls s sub sw j
    let k := r.program.length
    (∑ z : Space k → Bool, (basis w (z ∘ Sum.inl) * linkWord z) *
      (phase (PreparationGraph.bit (Adaptive.routeEdges r v) (localWord z)) *
        SlotSupport.coefficient z (v ∘ name (rid cut ls s sub sw j) k))) = RightReadout.routeColumn r v w := by
  intro r k
  have entry (a : Both (k+1)) (h : Trail k (k+1)) :
      linkWord (pack k (a,h)) *
        (phase (PreparationGraph.bit (Adaptive.routeEdges r v) (localWord (pack k (a,h)))) *
          SlotSupport.coefficient (pack k (a,h)) (v ∘ name (rid cut ls s sub sw j) k)) =
      node r.program (station (fun b => physicalHop k v b))
        (exitRow (Fin.last k) (r.exitWord v false) (r.exitWord v true)) a h := by
    rw [link_packed,graph_packed cut ls s sub sw j v _ _ _ (assigned _),coefficient_packed]
    simp only [node,station,single,rail,ite_true,ite_false,Bool.false_eq_true,Finset.prod_mul_distrib,exitRow,walsh]
    ring
  have initial (a : Both (k+1)) (h : Trail k (k+1)) : basis w (pack k (a,h) ∘ Sum.inl) =
      basis (fun i => w (false,i)) a.1 * basis (fun i => w (true,i)) a.2 := by
    have agree : pack k (a,h) ∘ Sum.inl = w ↔ (a.1 = fun i => w (false,i)) ∧ (a.2 = fun i => w (true,i)) := by
      constructor
      · intro e; exact ⟨funext fun i => congrFun e (false,i),funext fun i => congrFun e (true,i)⟩
      · rintro ⟨e,f⟩; funext p; rcases p with ⟨(_|_),i⟩
        · exact congrFun e i
        · exact congrFun f i
    simp only [basis,agree]
    split_ifs <;> simp_all
  refine ((pack k).sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type,←route_integral]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro h _
  rw [mul_assoc,entry,initial]

end
end DepthReduction.ProbeProgram.RoutePath

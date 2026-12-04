module

public import DepthReduction.SeedEntrance
public import DepthReduction.SeedSpatialCuts

/-! # Coefficients and support of the native seed entrance

The prepared Choi states multiply over physical clocks and sites. The
default graphs and interstage Bell connections preserve the zero support
of all source-label targets. The entrance Clifford consequently produces
the generated symplectic-transfer bits on every nonzero transcript.
-/

@[expose] public section
namespace DepthReduction.Seed.Native.Spatial
open Circuit NativeBank

private theorem family_mem {k : ℕ} {W : Type} (ids : List (Fin k)) (i : Fin k) (hi : i ∈ ids) (w : W) :
    ∃ q, FamilyPreparation.index (fun _ => W) ids q = ⟨i,w⟩ := by
  induction ids with
  | nil => contradiction
  | cons j ids ih =>
    rcases List.mem_cons.mp hi with rfl|h
    · exact ⟨Sum.inl w,rfl⟩
    · obtain ⟨q,hq⟩ := ih h
      exact ⟨.inr q,hq⟩

private theorem family_prod {k : ℕ} {W : Type} (ids : List (Fin k)) (v : Fin k × W → Bool)
    (f : Fin k → Ket W) :
    FamilyPreparation.product (fun _ => W) f ids
      (v ∘ sigmaProduct W ∘ FamilyPreparation.index (fun _ => W) ids) =
      (ids.map fun i => f i (fun w => v (i,w))).prod := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    change _ * FamilyPreparation.product _ f ids _ = _ * _
    exact congrArg (_ * ·) ih

theorem packed_coeff {W : Type} [DecidableEq W] (k : ℕ) (f : Fin k → Ket W) (v : Fin k × W → Bool) :
    packed k f v = ∏ i, f i (fun w => v (i,w)) := by
  classical
  let ids := List.finRange k
  let nd := List.nodup_finRange k
  let e := FamilyPreparation.layout (fun _ => W) (sigmaProduct W) ids nd
  have impossible (q : FamilyPreparation.Unused (fun _ => W) (sigmaProduct W) ids nd) : False := by
    rcases q with ⟨⟨j,w⟩,h⟩
    obtain ⟨r,hr⟩ := family_mem ids j (by simp [ids]) w
    exact h ⟨r,congrArg (sigmaProduct W) hr⟩
  have eq : (v ∘ e ∘ Sum.inr) = fun _ => false := funext fun q => (impossible q).elim
  change FamilyPreparation.product (fun _ => W) f ids _ * basis (fun _ => false) (v ∘ e ∘ Sum.inr) = _
  rw [eq]; simp only [basis,ite_true,mul_one]
  have h := family_prod ids v f
  rw [show (ids.map fun i => f i (fun w => v (i,w))).prod = _ from
    (by rw [← List.ofFn_eq_map,List.prod_ofFn] : _ = ∏ i, f i (fun w => v (i,w)))] at h
  exact h

private theorem stage_zero (l : Circuit.Layer (Fin n)) (v : Stage n → Bool) (i : Coord n)
    (h : stageState l v ≠ 0) : v (sourceAt i) = false := by
  have z : basis (fun _ : Pair n => false) (fun j => v (.inr (.inr (.inr (.inl j))))) ≠ 0 := by
    intro eq
    apply h
    simp only [stageState,tensor,Function.comp_def]
    rw [eq]; simp
  have e : (fun j => v (.inr (.inr (.inr (.inl j))))) = (fun _ => false) := by
    classical by_contra hn; exact z (by simp [basis,hn])
  exact congrFun e (coordinate i)

theorem state_coefficient (p : Program (Fin n)) (v : Fresh n p.length → Bool) :
    state p v = (∏ j, stageState (p.get j) (fun w => v (.inl (j,w)))) * Slots.scale^(2*n) := by
  simp only [state,tensor,packed_coeff,plusState,Function.comp_def]

theorem state_labels_zero (p : Program (Fin n)) (v : Fresh n p.length → Bool) (i : RowIndex p)
    (h : state p v ≠ 0) : v (.inl (i.1,sourceAt i.2)) = false := by
  apply stage_zero (p.get i.1) (fun w => v (.inl (i.1,w))) i.2
  intro bad
  apply h
  rw [state_coefficient,Finset.prod_eq_zero (Finset.mem_univ i.1) bad,zero_mul]

theorem placed_preserves_zero {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
    (e : A ↪ B) (p : Program A) (w : B) (outside : w ∉ Set.range e)
    (φ : Ket B) (blank : ∀ v, φ v ≠ 0 → v w = false)
    (y : B → Bool) (h : run (placed e p) φ y ≠ 0) : y w = false := by
  classical
  by_contra bad
  apply h
  have exp : φ = ∑ x : B → Bool, φ x • basis x := by
    funext v; simp [Finset.sum_apply,basis,mul_ite]
  rw [← linearRun_apply,exp,map_sum]
  simp only [map_smul,linearRun_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,placed_basis,relabel,tensor]
  apply Finset.sum_eq_zero; intro x _
  by_cases hx : φ x = 0
  · simp [hx]
  · have delta : (y ∘ complete e) ∘ Sum.inr ≠ fun a : Outside e => x a.val := by
      intro he
      have e' : y w = x w := congrFun he ⟨w,outside⟩
      exact bad (e'.trans (blank x hx))
    simp [basis,delta]

private theorem graph_avoids (p : Program (Fin n)) (i : RowIndex p) :
    (.inl (i.1,sourceAt i.2) : Fresh n p.length) ∉ Set.range (numbered (graphPorts p)) := by
  rintro ⟨z,hz⟩
  have bad (side : Bool) (a : GraphPair p) :
      stationPort p side a ≠ .inl (i.1,sourceAt i.2) := by
    intro h
    have r := (stationPort_name p side a).symm.trans (congrArg (unname _) h)
    rcases i with ⟨j,c⟩
    simp [unname,sourceAt] at r
  rcases z with r|r
  · exact bad _ _ hz
  · exact bad _ _ hz

theorem resource_labels_zero (p : Program (Fin n)) (v : Fresh n p.length → Bool) (i : RowIndex p)
    (h : resource p v ≠ 0) : v (.inl (i.1,sourceAt i.2)) = false := by
  rw [← prepareAll_exact,prepareAll,run_append,prepare_exact] at h
  exact placed_preserves_zero _ _ _ (graph_avoids p i) _ (fun x => state_labels_zero p x i) v h

private theorem connect_avoids (p : Program (Fin n)) (i : RowIndex p) :
    labelPort p i ∉ Set.range (numbered (linkPorts p)) := by
  rintro ⟨z,hz⟩
  have bad (a : Link p) (axis : Axis) : measured p a.1 (a.2,axis) ≠ labelPort p i := by
    intro h
    have eq := (label_decode p _ i).2 h
    rw [measure_label_free] at eq; contradiction
  rcases z with r|r
  · exact bad _ .Z hz
  · exact bad _ .X hz

/-- The output coordinates used by the native seed banks are exactly the
required transferred Bell records for every superposition of original data. -/
theorem entrance_label (p : Program (Fin n)) (ψ : Ket (Fin n)) (v : Physical n p.length → Bool)
    (i : RowIndex p) (h : run (entrance p) (tensor ψ (resource p)) v ≠ 0) :
    v (labelPort p i) = rowBits (ofPhysical (p.get i.1)).transfer
      (bellBits (fun q => v (downstream p (i.1,q))) (fun q => v (upstream p (i.1,q)))) i.2 := by
  rw [entrance,run_append] at h
  apply observed_label _ _ _ _ _ h
  intro y nonzero
  apply placed_preserves_zero _ _ _ (connect_avoids p i) _ _ _ nonzero
  intro x hx
  apply resource_labels_zero p (x ∘ Sum.inr) i
  intro vanish; apply hx; simp [tensor,vanish]

end DepthReduction.Seed.Native.Spatial

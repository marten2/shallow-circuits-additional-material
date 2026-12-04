module

public import DepthReduction.SiteReadoutPartition
public import DepthReduction.NativeBlockBasis
public import DepthReduction.SignConnection

/-! # Data-exit and one-hot registers inside a generated site fiber -/

@[expose] public section
namespace DepthReduction.Pairing.Preparation.SiteReadout
open Circuit SiteCompiler BlockBasis
variable {A : Type} [DecidableEq A] (cut : A → Bool) (ls rs : List (OldSite A))

abbrev MaskPorts (k : ℕ) := LiveMask k × Fin (2^k)
abbrev SignPorts (k : ℕ) := Fin k ⊕ MaskPorts k
def isLeft (i : Index ls rs) := i.elim (fun _ => true) (fun _ => false)

def signWire (s : OldSite A) (early : Bool) : SignPorts s.axes.length → Wire
  | .inl i => .dataExit s.id i none
  | .inr (m,j) => hotName s early (maskPositions _ m.val) j

omit [DecidableEq A] in
theorem signWire_inj (s : OldSite A) (early : Bool) : Function.Injective (signWire s early) := by
  have mask : Function.Injective (fun m : LiveMask s.axes.length => (maskPositions _ m.val).map Fin.val) :=
    fun _ _ h => Subtype.ext (mask_injective _ (List.map_injective_iff.mpr Fin.val_injective h))
  rintro (i|⟨m,j⟩) (i'|⟨m',j'⟩) h <;> cases early <;> simp [signWire,hotName] at h ⊢
  all_goals first | exact Fin.ext h | exact ⟨mask h.1,Fin.ext h.2⟩

private theorem touches (s : OldSite A) (early : Bool) (hs : s ∈ if early then ls else rs)
    (sub : List (Fin s.axes.length)) (used : sub ∈ subsets s.axes.length) (j : Fin (2^s.axes.length)) :
    ∃ q, paperName cut ls rs q = hotName s early sub j := by
  have nn : s.axes.length ≠ 0 := by
    have nz : sub ≠ [] := by simpa using (List.mem_filter.mp used).2
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil sub nz
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt a.isLt)
  let m := 2^(s.axes.length-1)
  have size : 2^s.axes.length = 2*m := by
    have hk : s.axes.length = (s.axes.length-1)+1 := by omega
    nth_rw 1 [hk]; simp [pow_succ,m,Nat.mul_comm]
  let odd := sub.length%2 == 1
  let π := NativeBellMatching.siteMatching m odd false
  obtain ⟨⟨i,b⟩,eq⟩ := π.surjective (Fin.cast size j)
  let e : ℕ × ℕ := ((π (i,false)).val,(π (i,true)).val)
  have em : e ∈ matching (2^s.axes.length) odd false := by
    rw [size,←NativeBellMatching.generated_pairs]
    exact List.mem_map.mpr ⟨i,by simp,rfl⟩
  obtain ⟨q,t,hq,ht,_,_⟩ := one_hot_ports cut ls rs s early hs sub used false em false
  have atPos := congrArg Fin.val eq
  cases b
  · exact ⟨q,hq.trans (congrArg (hotName s early sub) atPos)⟩
  · exact ⟨t,ht.trans (congrArg (hotName s early sub) atPos)⟩

theorem located (i : Index ls rs) (x : SignPorts (site ls rs i).axes.length) :
    ∃ q : Fiber cut ls rs i, paperName cut ls rs q.val = signWire (site ls rs i) (isLeft ls rs i) x := by
  let s := site ls rs i
  have hs : s ∈ if isLeft ls rs i then ls else rs := by cases i <;> apply List.get_mem
  have both : s ∈ ls ∨ s ∈ rs := by cases i with | inl i => exact Or.inl (ls.get_mem _) | inr i => exact Or.inr (rs.get_mem _)
  obtain ⟨q,hq⟩ : ∃ q, paperName cut ls rs q = signWire s (isLeft ls rs i) x := by
    rcases x with d|⟨m,j⟩
    · exact has_exit cut ls rs s both d
    · exact touches cut ls rs s _ hs _ (mask_emitted _ m.property) j
  refine ⟨⟨q,?_⟩,hq⟩
  rw [hq]
  rcases x with d|⟨m,j⟩
  · rfl
  · cases i <;> rfl

/-- Native data exits and every emitted one-hot mask use their actual named
physical qubits. The readout registers exist even if a site has no receivers. -/
noncomputable def signPorts (i : Index ls rs) : SignPorts (site ls rs i).axes.length ↪ Fiber cut ls rs i where
  toFun x := (located cut ls rs i x).choose
  inj' x y eq := signWire_inj _ _ ((located cut ls rs i x).choose_spec.symm.trans
    ((congrArg (fun q : Fiber cut ls rs i => paperName cut ls rs q.val) eq).trans (located cut ls rs i y).choose_spec))

theorem signPorts_name (i : Index ls rs) (x : SignPorts (site ls rs i).axes.length) :
    paperName cut ls rs (signPorts cut ls rs i x).val = signWire (site ls rs i) (isLeft ls rs i) x :=
  (located cut ls rs i x).choose_spec

end DepthReduction.Pairing.Preparation.SiteReadout

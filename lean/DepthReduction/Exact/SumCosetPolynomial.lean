module

public import DepthReduction.Exact.SumCosetBase
public import DepthReduction.Exact.SumCosetWidth

/-! # Close the uniform-width strong induction for signed sum cosets -/

@[expose] public section

namespace DepthReduction.Exact.SumCosetPrep

open Circuit NativeBank BigOperators Manuscript.Assembly

noncomputable section

set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

private theorem fixed_cost {N : ℕ} (h : 2 ≤ N) (a : ℕ) : a ≤ N^(Nat.clog 2 a) :=
  (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_left h _)

private theorem add_width {N a b x y : ℕ} (h : 2 ≤ N) (hx : x ≤ N^a) (hy : y ≤ N^b) :
    x+y ≤ N^(a+b+1) := by
  have pos : 0 < N := by omega
  have wx := hx.trans (Nat.pow_le_pow_right pos (show a ≤ a+b by omega))
  have wy := hy.trans (Nat.pow_le_pow_right pos (show b ≤ a+b by omega))
  rw [pow_succ]
  calc
    _ ≤ N^(a+b)+N^(a+b) := Nat.add_le_add wx wy
    _ = N^(a+b)*2 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ h

private theorem probe_at_scale (b : ℕ) :
    RadixColumn.Size b + 1 = (2^b)^2 :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))

private theorem site_card (b : ℕ) :
    Fintype.card (RadixColumn.Site b) = (2^b)^2*(2*b) := by
  simp only [RadixColumn.Site, WeightFlagBank.Tests, WeightProbe.Probes,
    Fintype.card_prod, Fintype.card_fin, probe_at_scale]
  rw [← probe_at_scale b]
  rw [child_probe_width]

/-- At fixed tree height and digit count, the first compilation has width
polynomial in the parent scale and the second sees that width plus the
parallel child scratch. -/
theorem radix_width_step {F : ℕ} (compile_bound : ∀ M N, 2 ≤ N → M ≤ N →
      mainPolynomial M secondDepth * (2*M+2)^(mainExponent*(secondDepth+1)^2) ≤ N^F)
    (h r : ℕ) :
    ∃ A, ∀ N b s k W, 2 ≤ N → 1 ≤ b → 2^b ≤ N → s+1 ≤ N → 2^(k+1) ≤ N →
      s ≤ (2^b)^h → k+1 ≤ b*r → 1 ≤ W →
      (∀ j, j < 2*b → Prepared (RadixColumn.Size b) j W) →
      Prepared s k ((N^A * W)^F) := by
  obtain ⟨C,E,H⟩ := parent_online
  obtain ⟨G,subtractor⟩ := bounded_subtractor
  let D := 2*(5*(h*(5*(r*(30*Manuscript.depthBound+119))+1))+1) + 4*Manuscript.depthBound
  obtain ⟨J,_,firstWidth⟩ := compilerWidth_pow D
  let Q := Nat.clog 2 (r+1) + 1 + Nat.clog 2 C + 3*E + 2*G + h + 2
  let P := 2*Q+4
  refine ⟨P*J+h+5,fun N b s k W n2 b1 bN sn kn fit le w1 child => ?_⟩
  have pos : 0 < N := by omega
  let B := 2^b
  have b2 : 2 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 2) b1
  have bn : b ≤ N := (Nat.lt_two_pow_self (n := b)).le.trans bN
  have kn' : k+1 ≤ N := (Nat.lt_two_pow_self (n := k+1)).le.trans kn
  have index (t : RadixColumn.Site b) : t.2.val < 2*b := by
    have ht := t.2.isLt
    change t.2.val < Nat.clog 2 ((2^b)^2-1+1) at ht
    exact ht.trans_le (child_probe_width b).le
  classical
  choose a childProg depthChild widthChild z _ childAct using
    fun t : RadixColumn.Site b => child t.2.val (index t)
  have pres (t : RadixColumn.Site b) :
      run (childProg t) (basis (fun _ => false)) =
        tensor (z t • SumCoset.signed (RadixColumn.Size b+1) t.2.val) (basis (fun _ => false)) := by
    rw [childAct t,clean_tensor]
    funext x
    exact (mul_assoc _ _ _).symm
  obtain ⟨U,sub,ds,ws,es⟩ := subtractor (k+1)
  obtain ⟨R,S,ρ,p,q,dp,dq,wp,wq,ep,eq⟩ :=
    H b r h s (k+1) Manuscript.depthBound le fit U sub es a childProg z depthChild pres
  have onlineD : depth p ≤ D := dp.trans (Nat.add_le_add_left ds _)
  have msize : Fintype.card ((Fin (s+1) × Fin (k+1)) ⊕ R.Wire) ≤ N^P := by
    have nn : SumTree.nodes B h ≤ N^h := (Nat.le_succ _).trans
      ((node_count_le B h b2).trans (Nat.pow_le_pow_left bN _))
    have nt : B^h ≤ N^h := Nat.pow_le_pow_left bN _
    have nm : (r+1)*b ≤ N^(Nat.clog 2 (r+1)+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (fixed_cost n2 _) bn
    have rm : r*b ≤ (r+1)*b := Nat.mul_le_mul_right _ (by omega)
    have c3 : B+4 ≤ N^3 := by
      have n4 : 4 ≤ N^2 := Nat.pow_le_pow_left n2 2
      have p4 : N*4 ≤ N^3 := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ n4
      omega
    have rc : C*(B+4)^E ≤ N^(Nat.clog 2 C+3*E) := by
      rw [pow_add,pow_mul]
      exact Nat.mul_le_mul (fixed_cost n2 _) (Nat.pow_le_pow_left c3 _)
    have sw : Fintype.card U.Wire ≤ N^(2*G) := by
      apply ws.trans
      rw [pow_mul]
      apply Nat.pow_le_pow_left
      rw [show k+1+1 = (k+1)+1 by rfl,pow_succ,pow_two]
      exact Nat.mul_le_mul kn n2
    let T := N^Q
    have elevate (i : ℕ) (hi : i ≤ Q) : N^i ≤ T := Nat.pow_le_pow_right pos hi
    have Hn := nn.trans (elevate _ (by dsimp [Q]; omega))
    have Ht := nt.trans (elevate _ (by dsimp [Q]; omega))
    have Hm := nm.trans (elevate _ (by dsimp [Q]; omega))
    have Hr := rm.trans Hm
    have Hc := rc.trans (elevate _ (by dsimp [Q]; omega))
    have Hs := sw.trans (elevate _ (by dsimp [Q]; omega))
    have nSquared : N ≤ N^2 := by
      simpa only [pow_one] using Nat.pow_le_pow_right pos (by decide : 1 ≤ 2)
    have Hk := kn'.trans (nSquared.trans (elevate _ (by dsimp [Q]; omega)))
    have Hl : (s+1)*(k+1) ≤ T := (Nat.mul_le_mul sn kn').trans
      ((pow_two N).ge.trans (elevate _ (by dsimp [Q]; omega)))
    have prod : B^h*(r*b) ≤ T*T := Nat.mul_le_mul Ht Hr
    have summand : r*b + ((r+1)*b+r*b) + C*(B+4)^E ≤ 4*T := by omega
    have num := Nat.mul_le_mul Hn summand
    have small : T ≤ T*T := by
      have q1 : 1 ≤ T := by omega
      exact (Nat.mul_one T).ge.trans (Nat.mul_le_mul_left _ q1)
    have total : Fintype.card ((Fin (s+1) × Fin (k+1)) ⊕ R.Wire) ≤ 9*(T*T) := by
      simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      change Fintype.card R.Wire ≤ B^h*(r*b)+ (k+1) +
        (r*b + SumTree.nodes B h*(r*b+((r+1)*b+r*b)+C*(B+4)^E)+Fintype.card U.Wire) at wp
      have mul : T*(4*T) = 4*(T*T) := by ring
      rw [mul] at num
      omega
    apply total.trans
    have n16 : 9 ≤ N^4 := (by decide : 9 ≤ 2^4).trans (Nat.pow_le_pow_left n2 _)
    calc
      _ ≤ N^4*(T*T) := Nat.mul_le_mul_right _ n16
      _ = N^P := by dsimp only [T,P]; rw [← pow_add, ← pow_add]; congr 1; omega
  have prep_width : Fintype.card S.Wire ≤ N^(h+4)*W := by
    have nodes : SumTree.nodes B h ≤ N^h := (Nat.le_succ _).trans
      ((node_count_le B h b2).trans (Nat.pow_le_pow_left bN _))
    have width_t (t : RadixColumn.Site b) : Fintype.card (a t).Wire ≤ W := by
      have wt := widthChild t
      rw [Fintype.card_sum] at wt
      omega
    have sum : (∑ t, Fintype.card (a t).Wire) ≤ N^4*W := by
      have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (RadixColumn.Site b)))
        (fun t _ => width_t t)
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
      apply hs.trans
      apply Nat.mul_le_mul_right
      rw [site_card]
      have r2 : 2*b ≤ N^2 := (Nat.mul_le_mul n2 bn).trans_eq (pow_two N).symm
      exact (Nat.mul_le_mul (Nat.pow_le_pow_left bN 2) r2).trans_eq (pow_add N 2 2).symm
    rw [wq]
    exact (Nat.mul_le_mul nodes sum).trans_eq (by rw [← Nat.mul_assoc, ← pow_add])
  obtain ⟨v,c,dc,wc,zc⟩ :=
    compile_parent_step R S ρ p q (N^P) D msize onlineD dq eq ep
  refine ⟨v,c,dc,wc.trans ?_,zc⟩
  let M := mainPolynomial (N^P) D * (2*N^P+2)^(mainExponent*(D+1)^2) + Fintype.card S.Wire
  let total := N^(P*J+h+5)*W
  have first : mainPolynomial (N^P) D * (2*N^P+2)^(mainExponent*(D+1)^2) ≤ N^(P*J) := by
    have np : 2 ≤ N^P := n2.trans (by
      simpa only [pow_one] using Nat.pow_le_pow_right pos (show 1 ≤ P by dsimp [P]; omega))
    exact (firstWidth (N^P) (N^P) np le_rfl).trans_eq (pow_mul _ _ _).symm
  have mt : M ≤ total := by
    have scale : N^(P*J)+N^(h+4) ≤ N^(P*J+h+5) := by
      have ex : P*J+(h+4)+1 = P*J+h+5 := by omega
      rw [← ex]
      exact add_width n2 le_rfl le_rfl
    calc
      M ≤ (N^(P*J)+N^(h+4))*W := by
        dsimp only [M]
        rw [Nat.add_mul]
        exact Nat.add_le_add (first.trans ((Nat.mul_one _).ge.trans (Nat.mul_le_mul_left _ w1))) prep_width
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        exact scale
  have t2 : 2 ≤ total := by
    have tn : N ≤ N^(P*J+h+5) := by
      simpa only [pow_one] using Nat.pow_le_pow_right pos (by omega : 1 ≤ P*J+h+5)
    exact (n2.trans tn).trans ((Nat.mul_one _).ge.trans (Nat.mul_le_mul_left _ w1))
  exact compile_bound M total t2 mt

/-- Uniform clean preparation from zero ancillas with the manuscript's
common unit-phase convention. The scale bounds the arity and modulus. -/
theorem sumCoset_prep_poly :
    ∃ K : ℕ, ∀ N s k, s+1 ≤ N → 2^(k+1) ≤ N → Prepared s k (N^K) := by
  classical
  obtain ⟨F,fpos,compiler⟩ := compilerWidth_pow secondDepth
  let L := 4*F+1
  let cutoff := 2^L
  let H := 2*L
  obtain ⟨A, step⟩ := radix_width_step compiler H H
  obtain ⟨E, base⟩ := finite_base cutoff
  let Admissible (N w : ℕ) :=
    ∀ s k, s+1 ≤ N → 2^(k+1) ≤ N → Prepared s k w
  have feasible (N : ℕ) (n2 : 2 ≤ N) : ∃ w, Admissible N w := by
    obtain ⟨g,b⟩ := finite_base (N+1)
    exact ⟨N^g,fun s k hs hk => b N s k n2 (Nat.lt_succ_self N) hs hk⟩
  let W (N : ℕ) := if h : 2 ≤ N then Nat.find (feasible N h) else 0
  have best (N : ℕ) (n2 : 2 ≤ N) : Admissible N (W N) := by
    simpa only [W,dite_eq_left n2] using Nat.find_spec (feasible N n2)
  have minimize (N w : ℕ) (n2 : 2 ≤ N) (a : Admissible N w) : W N ≤ w := by
    simp only [W,dite_eq_left n2]
    exact Nat.find_min' _ a
  let b (N : ℕ) := N.log2/L
  let child (N : ℕ) := (2^(b N))^2
  have radix (N : ℕ) (large : cutoff ≤ N) :
      2 ≤ 2^(b N) ∧ (child N)^(2*F) ≤ N ∧ child N < N ∧ N ≤ (2^(b N))^H := by
    have npos : N ≠ 0 := Nat.ne_of_gt ((Nat.two_pow_pos L).trans_le large)
    have big : L ≤ N.log2 := (Nat.le_log2 npos).2 large
    exact safe_radix F N fpos big
  have cut2 : 2 ≤ cutoff := Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [L]; omega : 1 ≤ L)
  have base_w (N : ℕ) (positive : 0 < N) (small : N < cutoff) : W N ≤ N^(2*F*E) := by
    by_cases n2 : 2 ≤ N
    · have h := minimize N (N^E) n2 (fun s k hs hk => base N s k n2 small hs hk)
      have de : E ≤ 2*F*E := by
        simpa only [one_mul] using Nat.mul_le_mul_right E (show 1 ≤ 2*F by omega)
      exact h.trans (Nat.pow_le_pow_right positive de)
    · simp [W,n2]
  have small_w (N : ℕ) (_ : 0 < N) (large : cutoff ≤ N) :
      0 < child N ∧ child N < N ∧ (child N)^(2*F) ≤ N := by
    obtain ⟨_,shrink,smaller,_⟩ := radix N large
    exact ⟨by dsimp [child]; positivity,smaller,shrink⟩
  have step_w (N : ℕ) (_ : 0 < N) (large : cutoff ≤ N) :
      W N ≤ (N^A * W (child N))^F := by
    have n2 := cut2.trans large
    obtain ⟨rad2,_,smaller,cap⟩ := radix N large
    have radixPos : 1 ≤ b N := by
      by_contra! h
      have hb : b N = 0 := by omega
      simp [hb] at rad2
    have rc : 2^(b N) ≤ child N := by
      simpa only [child,pow_one] using
        Nat.pow_le_pow_right (by positivity : 0 < 2^(b N)) (by decide : 1 ≤ 2)
    have c2 := rad2.trans rc
    have rN := rc.trans smaller.le
    have w1 : 1 ≤ W (child N) := by
      obtain ⟨a,p,d,w,ph⟩ := best (child N) c2 0 0 (by omega) c2
      rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at w
      omega
    apply minimize N _ n2
    intro s k hs hk
    have fits : s ≤ (2^(b N))^H := (show s ≤ N by omega).trans cap
    have words : k+1 ≤ b N*H := by
      have hp := hk.trans cap
      rw [← pow_mul] at hp
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
    apply step N (b N) s k (W (child N)) n2 radixPos rN hs hk fits words w1
    intro j hj
    apply best (child N) c2
    · exact (probe_at_scale (b N)).le
    · rw [show child N = 2^(2*b N) by dsimp [child]; rw [← pow_mul, Nat.mul_comm]]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have envelope := width_induction W child F A E cutoff base_w small_w step_w
  refine ⟨2*F*(A+E),fun N s k hs hk => ?_⟩
  have n2 : 2 ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k+1)).trans hk
  exact (best N n2 s k hs hk).mono (envelope N (by omega))


end
end DepthReduction.Exact.SumCosetPrep

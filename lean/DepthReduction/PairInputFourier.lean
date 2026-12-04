module

public import DepthReduction.PairDataOrder

/-! # Full Fourier expansion in the actual occurrence controls of the entrance

Each site has its own dependent tuple of controls. The operators on old
wires are composed in chronological order even when two queried wires coincide.
-/

@[expose] public section
namespace DepthReduction.Circuit.OrderedData

private def chainMap {I W : Type} (f : I → Ket W →ₗ[ℂ] Ket W) : List I → Ket W →ₗ[ℂ] Ket W
  | [] => LinearMap.id
  | i::is => (chainMap f is).comp (f i)

private theorem chain_apply {I W : Type} (f : I → Ket W →ₗ[ℂ] Ket W) (is : List I) (ψ : Ket W) :
    chainMap f is ψ = is.foldl (fun φ i => f i φ) ψ := by
  induction is generalizing ψ with
  | nil => rfl
  | cons i is ih => exact ih _

private theorem fin_expand {W : Type} (N : ℕ) (B : Fin N → Type) [∀ i, Fintype (B i)]
    (weight : (i : Fin N) → B i → ℂ) (M : (i : Fin N) → B i → Ket W →ₗ[ℂ] Ket W) (ψ : Ket W) :
    (List.finRange N).foldl (fun φ i => (∑ c, weight i c • M i c) φ) ψ =
      ∑ c : (i : Fin N) → B i, (∏ i, weight i (c i)) • (List.finRange N).foldl (fun φ i => M i (c i) φ) ψ := by
  induction N generalizing ψ with
  | zero => simp [List.finRange_zero]
  | succ N ih =>
    let F := fun c : (i : Fin (N+1)) → B i => (∏ i, weight i (c i)) •
      (List.finRange _).foldl (fun φ i => M i (c i) φ) ψ
    change _ = ∑ c, F c
    rw [←(Fin.consEquiv B).sum_comp F,Fintype.sum_prod_type,List.finRange_succ,List.foldl_cons,List.foldl_map]
    let T (i : Fin N) := ∑ c : B i.succ, weight i.succ c • M i.succ c
    change (List.finRange N).foldl (fun φ i => T i φ) ((∑ c, weight 0 c • M 0 c) ψ) = _
    rw [←chain_apply,LinearMap.sum_apply,map_sum]
    apply Finset.sum_congr rfl; intro c _
    rw [LinearMap.smul_apply,map_smul,chain_apply]
    change weight 0 c • (List.finRange N).foldl (fun φ i => (∑ t, weight i.succ t • M i.succ t) φ) (M 0 c ψ) = _
    rw [ih (fun i => B i.succ) (fun i => weight i.succ) (fun i => M i.succ) (M 0 c ψ),Finset.smul_sum]
    apply Finset.sum_congr rfl; intro cs _
    simp only [F,Fin.prod_univ_succ,List.finRange_succ,List.foldl_cons,List.foldl_map,smul_smul]
    rfl

theorem ordered_expansion {V W : Type} [Fintype V] [DecidableEq V] (vs : List V) (nd : vs.Nodup)
    (all : ∀ v, v ∈ vs) (B : V → Type) [∀ v, Fintype (B v)]
    (weight : (v : V) → B v → ℂ) (M : (v : V) → B v → Ket W →ₗ[ℂ] Ket W) (ψ : Ket W) :
    vs.foldl (fun φ v => (∑ c, weight v c • M v c) φ) ψ =
      ∑ c : (v : V) → B v, (∏ v, weight v (c v)) • vs.foldl (fun φ v => M v (c v) φ) ψ := by
  classical
  let e : Fin vs.length ≃ V := Equiv.ofBijective vs.get
    ⟨List.nodup_iff_injective_get.mp nd,fun v => List.mem_iff_get.mp (all v)⟩
  have list : (List.finRange vs.length).map e = vs := by rw [←List.ofFn_eq_map]; exact List.ofFn_get vs
  let f := fun c : (v : V) → B v => (∏ v, weight v (c v)) • vs.foldl (fun φ v => M v (c v) φ) ψ
  rw [←(Equiv.piCongrLeft' B e.symm).symm.sum_comp f]
  conv_lhs => rw [←list,List.foldl_map]
  rw [fin_expand]
  apply Finset.sum_congr rfl; intro c _
  let g := (Equiv.piCongrLeft' B e.symm).symm c
  have eq (i : Fin vs.length) : g (e i) = c i := by
    simpa only [g,Equiv.symm_symm] using (Equiv.piCongrLeft'_symm_apply_apply B e.symm c i)
  change _ = (∏ v, weight v (g v)) • vs.foldl (fun φ v => M v (g v) φ) ψ
  rw [←e.prod_comp (fun v => weight v (g v))]
  have fld := congrArg (fun xs : List V => xs.foldl (fun φ v => M v (g v) φ) ψ) list
  simp only [List.foldl_map,eq] at fld
  simp only [eq,fld]

end DepthReduction.Circuit.OrderedData

namespace DepthReduction.Paper.Composition.RoundState
open Circuit Circuit.OrderedData Circuit.ExtractionClifford Circuit.TerminalChain
open Pairing Pairing.RoundLayout OccurrenceGraph NativeBank
noncomputable section
variable (s : RoundState)
local notation "V" => Site s.chain.banks

abbrev ProbeControls := (v : V) → Fin (term s.chain.banks v).length → Bool

def rowCoefficient (r : s.fresh.Wire → Bool) (v : V) (c : Fin (term s.chain.banks v).length → Bool) :=
  coefficient (s.rowControl r v) (s.rowOffset r v) c coordAll

def controlledRow (v : V) (c : Fin (term s.chain.banks v).length → Bool) :=
  wordLinear (siteAxes (s.siteQuery v) (s.siteX v) (List.finRange _)) c

def entranceWord (c : s.ProbeControls) (ψ : Ket s.old.Wire) :=
  (RoundEntrance.sites s.chain.banks).foldl (fun φ v => s.controlledRow v (c v) φ) ψ

theorem entranceWord_native (t : s.fresh.Wire → Bool) (ψ : Ket s.old.Wire) :
    s.entranceWord (fun v i => t (RoundEntrance.probePort s.chain.banks s.chain.cut ⟨v,i⟩)) ψ = word s.inputAxes t ψ := by
  let phys (v : V) := (List.finRange (term s.chain.banks v).length).map
    (fun i => RoundEntrance.Placed.physicalAxis s.chain.banks s.chain.cut s.entranceData ⟨v,i⟩)
  have one (v : V) (φ : Ket s.old.Wire) :
      s.controlledRow v (fun i => t (RoundEntrance.probePort s.chain.banks s.chain.cut ⟨v,i⟩)) φ = word (phys v) t φ := by
    have go (us : List (Fin (term s.chain.banks v).length)) (φ : Ket s.old.Wire) :
        word (siteAxes (s.siteQuery v) (s.siteX v) us) (fun i => t (RoundEntrance.probePort s.chain.banks s.chain.cut ⟨v,i⟩)) φ =
        word (us.map fun i => RoundEntrance.Placed.physicalAxis s.chain.banks s.chain.cut s.entranceData ⟨v,i⟩) t φ := by
      induction us generalizing φ with
      | nil => rfl
      | cons i us ih => exact ih _
    exact go _ _
  have seq (vs : List V) (φ : Ket s.old.Wire) :
      vs.foldl (fun φ v => s.controlledRow v (fun i => t (RoundEntrance.probePort s.chain.banks s.chain.cut ⟨v,i⟩)) φ) φ =
      word (vs.flatMap phys) t φ := by
    induction vs generalizing φ with
    | nil => rfl
    | cons v vs ih => rw [List.foldl_cons,one,ih,List.flatMap_cons]; exact (word_append (phys v) (vs.flatMap phys) t φ).symm
  exact seq _ _

/-- Product of the exact local readouts on the original native data word,
with arbitrary repeated literals and retained spectators. -/
theorem fourier_data (r : s.fresh.Wire → Bool) (ψ : Ket s.old.Wire) :
    (∑ c : s.ProbeControls, (∏ v : V, s.rowCoefficient r v (c v)) • s.entranceWord c ψ) =
      word s.outputAxes r (conjugatedBanks [] s.steps ψ) := by
  rw [←s.extracted_data]
  exact (ordered_expansion _ (RoundEntrance.sites_nodup _) (RoundEntrance.mem_sites _) _ (s.rowCoefficient r) s.controlledRow ψ).symm

theorem scaled_fourier_data (r : s.fresh.Wire → Bool) (c₀ : ℂ) (ψ : Ket s.old.Wire) :
    (∑ c : s.ProbeControls, (c₀ * ∏ v : V, s.rowCoefficient r v (c v)) • s.entranceWord c ψ) =
      word s.outputAxes r (c₀ • conjugatedBanks [] s.steps ψ) := by
  rw [word_scale,←fourier_data,Finset.smul_sum]
  simp only [smul_smul]

end
end DepthReduction.Paper.Composition.RoundState

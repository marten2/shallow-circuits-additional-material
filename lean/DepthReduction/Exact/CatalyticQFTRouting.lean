module

public import DepthReduction.Exact.CatalyticQFTMaskPhysical
public import DepthReduction.Exact.PhaseGradientPreparation

@[expose] public section

namespace DepthReduction.Exact.CatalyticQFT

open Circuit DyadicCatalysis SubtractionPreparation
open scoped InnerProductSpace

noncomputable section

set_option synthInstance.maxSize 4096

abbrev MaskFourierSpine (n : ℕ) := Words n ⊕ Words n

abbrev MaskPhasePrivate (n : ℕ) (R S : Type) := Fin n ⊕ (R ⊕ S)

abbrev MaskPhaseWire (n : ℕ) (R S : Type) :=
  (Words n ⊕ Fin n) ⊕ (R ⊕ (Fin n ⊕ S))

/-- The active word and its idle partner occupy the first bank; the
retained Fourier output and supplied gradient occupy the second bank. -/
def maskFourierRoute (n : ℕ) (R S E : Type) :
    (MaskPhaseWire n R S ⊕ (Fin n ⊕ E)) ≃
      MaskFourierSpine n ⊕ (MaskPhasePrivate n R S ⊕ E) where
  toFun
    | .inl (.inl (.inl (.inl i))) => .inl (.inl (.inl i))
    | .inl (.inl (.inl (.inr i))) => .inl (.inr (.inl i))
    | .inl (.inl (.inr i)) => .inr (.inl (.inl i))
    | .inl (.inr (.inl i)) => .inr (.inl (.inr (.inl i)))
    | .inl (.inr (.inr (.inl i))) => .inl (.inr (.inr i))
    | .inl (.inr (.inr (.inr i))) => .inr (.inl (.inr (.inr i)))
    | .inr (.inl i) => .inl (.inl (.inr i))
    | .inr (.inr i) => .inr (.inr i)
  invFun
    | .inl (.inl (.inl i)) => .inl (.inl (.inl (.inl i)))
    | .inl (.inl (.inr i)) => .inr (.inl i)
    | .inl (.inr (.inl i)) => .inl (.inl (.inl (.inr i)))
    | .inl (.inr (.inr i)) => .inl (.inr (.inr (.inl i)))
    | .inr (.inl (.inl i)) => .inl (.inl (.inr i))
    | .inr (.inl (.inr (.inl i))) => .inl (.inr (.inl i))
    | .inr (.inl (.inr (.inr i))) => .inl (.inr (.inr (.inr i)))
    | .inr (.inr i) => .inr (.inr i)
  left_inv := by rintro ((((i|i)|i)|(i|(i|i)))|(i|i)) <;> rfl
  right_inv := by rintro (((i|i)|(i|i))|((i|(i|i))|i)) <;> rfl

/-- Turn the first stage's active word into the second stage's idle
word while retaining the same Fourier and catalyst wires. -/
def maskFourierSwap (n : ℕ) (F U : Type) :
    MaskFourierSpine n ⊕ (F ⊕ U) ≃ MaskFourierSpine n ⊕ (U ⊕ F) :=
  Equiv.sumCongr (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)) (Equiv.sumComm _ _)

def maskRouteStage {n : ℕ} {R S E : Type}
    [DecidableEq R] [DecidableEq S] [DecidableEq E] (p : Program (MaskPhaseWire n R S)) :
    Program (MaskFourierSpine n ⊕ (MaskPhasePrivate n R S ⊕ E)) :=
  (parallel p ([] : Program (Fin n ⊕ E))).map
    (Layer.rename (maskFourierRoute n R S E).toEmbedding)

theorem maskRouteStage_depth {n : ℕ} {R S E : Type}
    [DecidableEq R] [DecidableEq S] [DecidableEq E] (p : Program (MaskPhaseWire n R S)) :
    depth (maskRouteStage (E := E) p) = depth p := by
  change (List.map _ _).length = depth p
  rw [List.length_map]
  exact (parallel_depth p ([] : Program (Fin n ⊕ E))).trans (Nat.max_zero _)

/-- A routed stage acts on every slice of the idle word and of all the
other private work, including when those registers are entangled. -/
theorem maskRouteStage_slice {n : ℕ} {R S E : Type}
    [Fintype E] [DecidableEq R] [DecidableEq S] [DecidableEq E]
    (p : Program (MaskPhaseWire n R S)) (φ : Ket (MaskPhaseWire n R S ⊕ (Fin n ⊕ E)))
    (y : Fin n ⊕ E → Bool) :
    Spectator.slice (relabel (maskFourierRoute n R S E).symm
      (run (maskRouteStage p) (relabel (maskFourierRoute n R S E) φ))) y =
      run p (Spectator.slice φ y) := by
  rw [maskRouteStage,rename_run]
  have cancel (ψ : Ket (MaskPhaseWire n R S ⊕ (Fin n ⊕ E))) :
      relabel (maskFourierRoute n R S E).symm (relabel (maskFourierRoute n R S E) ψ) = ψ := by
    funext x
    simp [relabel,Function.comp_def]
  rw [cancel]
  exact Spectator.parallel_slice _ _ _

/-- When pulling the compact inverse through a wire layout, each
spectator slice follows the compact inverse of the native local program. -/
theorem mask_route_inverse_slice {I J W : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [DecidableEq W]
    (e : I ⊕ J ≃ W) (p : Program I) (φ : Ket (I ⊕ J)) (y : J → Bool) :
    let placed := (parallel p ([] : Program J)).map (Layer.rename e.toEmbedding)
    Spectator.slice (relabel e.symm (run (Inverse.compact placed) (relabel e φ))) y =
      run (Inverse.compact p) (Spectator.slice φ y) := by
  dsimp only
  let q := parallel p ([] : Program J)
  have onto : Function.Surjective (linearRun q) := by
    apply LinearMap.surjective_of_injective
    intro a b eq
    simp only [linearRun_apply] at eq
    simpa only [Inverse.compact_cancel] using congrArg (run (Inverse.compact q)) eq
  obtain ⟨χ,hχ⟩ := onto φ
  rw [linearRun_apply] at hχ
  rw [← hχ]
  change Spectator.slice (relabel e.symm
    (run (Inverse.compact (q.map (Layer.rename e.toEmbedding))) (relabel e (run q χ)))) y =
    run (Inverse.compact p) (Spectator.slice (run q χ) y)
  rw [← rename_run e q χ,Inverse.compact_cancel]
  have cancel : relabel e.symm (relabel e χ) = χ := by
    funext w
    simp [relabel,Function.comp_def]
  rw [cancel]
  change Spectator.slice χ y =
    run (Inverse.compact p) (Spectator.slice (run (parallel p ([] : Program J)) χ) y)
  rw [Spectator.parallel_slice,Inverse.compact_cancel]

/-- A compact inverse of a placed native program has the local inverse
action at every spectator word. -/
theorem mask_place_inverse_apply {I W : Type} [Fintype I] [Fintype W]
    [DecidableEq I] [DecidableEq W] (ports : I ↪ W) (p : Program I)
    (φ : Ket W) (y : W → Bool) :
    run (Inverse.compact (Manuscript.Pair.placeProg ports p)) φ y =
      run (Inverse.compact p) (fun a => φ (Manuscript.Pair.glue ports a y)) (y ∘ ports) := by
  classical
  let e := Manuscript.Pair.placeEquiv ports
  let χ := relabel e.symm φ
  let spec : Manuscript.Pair.PlaceOut ports → Bool := fun i => y i.1
  have inv : relabel e χ = φ := by
    funext w
    simp [χ,relabel,Function.comp_def]
  let bits := y ∘ ports
  have atWord : Sum.elim bits spec ∘ e.symm = y := by
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    rcases i with i|i <;> simp [e,bits,spec,Function.comp_def]
  have atSlice : Spectator.slice χ spec = fun i => φ (Manuscript.Pair.glue ports i y) := by
    funext i
    rfl
  have hs := congrFun (mask_route_inverse_slice e p χ spec) bits
  change Spectator.slice
    (relabel e.symm (run (Inverse.compact (Manuscript.Pair.placeProg ports p)) (relabel e χ))) spec bits =
    _ at hs
  rw [inv,atSlice] at hs
  change run (Inverse.compact (Manuscript.Pair.placeProg ports p)) φ
    (Sum.elim bits spec ∘ e.symm) = _ at hs
  rwa [atWord] at hs

/-- A ket with a fixed factor on the supplied catalyst wires. The
complement may be in an arbitrary joint state. -/
def MaskCatalystSector {C W : Type} (ports : C ↪ W) (γ : Ket C) (φ : Ket W) : Prop :=
  ∃ ψ : Ket (Manuscript.Pair.PlaceOut ports),
    φ = relabel (Manuscript.Pair.placeEquiv ports) (tensor γ ψ)

/-- Taking a compact inverse on disjoint wires preserves the actual
supplied catalyst factor on arbitrary spectator states. -/
theorem mask_disjoint_compact_preserves {I C W : Type}
    [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
    (ports : I ↪ W) (catalyst : C ↪ W) (p : Program I)
    (disjoint : ∀ i j, ports i ≠ catalyst j) (γ : Ket C) (φ : Ket W)
    (h : MaskCatalystSector catalyst γ φ) :
    MaskCatalystSector catalyst γ (run (Inverse.compact (Manuscript.Pair.placeProg ports p)) φ) := by
  classical
  obtain ⟨ψ,rfl⟩ := h
  let e := Manuscript.Pair.placeEquiv catalyst
  let localPorts : I ↪ Manuscript.Pair.PlaceOut catalyst :=
    ⟨fun i => ⟨ports i,by rintro ⟨j,hj⟩; exact disjoint i j hj.symm⟩,
      fun i j h => ports.injective (congrArg Subtype.val h)⟩
  let ψ' := run (Inverse.compact (Manuscript.Pair.placeProg localPorts p)) ψ
  refine ⟨ψ',?_⟩
  have split (y : W → Bool) : relabel e (tensor γ ψ) y =
      γ (y ∘ catalyst) * ψ (fun j => y j.1) := by
    simp [relabel,tensor,e,Function.comp_def]
  have split' (y : W → Bool) : relabel e (tensor γ ψ') y =
      γ (y ∘ catalyst) * ψ' (fun j => y j.1) := by
    simp [relabel,tensor,e,Function.comp_def]
  funext y
  rw [mask_place_inverse_apply,split']
  have sector (a : I → Bool) : Manuscript.Pair.glue ports a y ∘ catalyst = y ∘ catalyst := by
    funext j
    apply Manuscript.Pair.glue_out
    rintro ⟨i,hi⟩
    exact disjoint i j hi
  have work (a : I → Bool) : (fun j : Manuscript.Pair.PlaceOut catalyst =>
      Manuscript.Pair.glue ports a y j.1) =
      Manuscript.Pair.glue localPorts a (fun j => y j.1) := by
    funext j
    by_cases hj : j ∈ Set.range localPorts
    · obtain ⟨i,rfl⟩ := hj
      change Manuscript.Pair.glue ports a y (ports i) =
        Manuscript.Pair.glue localPorts a _ (localPorts i)
      rw [Manuscript.Pair.glue_e,Manuscript.Pair.glue_e]
    · rw [Manuscript.Pair.glue_out _ _ _ _ hj,Manuscript.Pair.glue_out]
      rintro ⟨i,hi⟩
      exact hj ⟨i,Subtype.ext hi⟩
  have packed : (fun a => relabel e (tensor γ ψ) (Manuscript.Pair.glue ports a y)) =
      γ (y ∘ catalyst) • (fun a => ψ (Manuscript.Pair.glue localPorts a (fun j => y j.1))) := by
    funext a
    rw [split,sector,work]
    rfl
  change _ = _ * run (Inverse.compact (Manuscript.Pair.placeProg localPorts p)) ψ (fun j => y j.1)
  rw [mask_place_inverse_apply,packed,← linearRun_apply,map_smul,Pi.smul_apply,linearRun_apply]
  rfl

/-- Preparation and unmasking on the same four word registers. The first
active word is the masked input; the second active word is the additive
mask. The intervening estimator has separate work and can use this
layout's one Fourier output and one gradient. -/
theorem native_mask_shared_fourier_stages_sector :
    ∃ C E A B P U G H C' E' A' B' P' U' G' H', ∀ n,
      ∃ (R S R' S' : Paper.Composition.Register)
        (prepare unmask : Program (MaskFourierSpine n ⊕
          (MaskPhasePrivate n R.Wire S.Wire ⊕ MaskPhasePrivate n R'.Wire S'.Wire))),
        depth prepare ≤ 1+2*maskProductDepth+Arithmetic.addDepth ∧
        depth unmask ≤ 4*(2*maskProductDepth+Arithmetic.addDepth) ∧
        Fintype.card R.Wire ≤ maskProductWork C E A B P U n ∧
        Fintype.card S.Wire ≤ Arithmetic.addWidth G H n ∧
        Fintype.card R'.Wire ≤ maskProductWork C' E' A' B' P' U' n ∧
        Fintype.card S'.Wire ≤ Arithmetic.addWidth G' H' n ∧
        (∀ (φ : Ket (MaskPhaseWire n R.Wire S.Wire ⊕
          (Fin n ⊕ MaskPhasePrivate n R'.Wire S'.Wire))) (y : _ → Bool) (ψ : Ket (Fin n)),
          let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (gradient n))
          let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
          Spectator.slice φ y = embed (tensor ψ (NativeBank.basis (fun _ : Fin n => false))) →
          Spectator.slice (relabel (maskFourierRoute n R.Wire S.Wire _).symm
            (run prepare (relabel (maskFourierRoute n R.Wire S.Wire _) φ))) y =
            embed (maskFourierLift n ψ)) ∧
        (∀ (φ : Ket (MaskPhaseWire n R'.Wire S'.Wire ⊕
          (Fin n ⊕ MaskPhasePrivate n R.Wire S.Wire))) (y : _ → Bool)
          (scale : ℂ) (z : (Fin n → Bool) → ZMod (2^n)) (ψ : Ket (Fin n)),
          let e := (maskFourierRoute n R'.Wire S'.Wire _).trans (maskFourierSwap n _ _)
          let resources := tensor (NativeBank.basis (fun _ : R'.Wire => false))
            (cleanInput (A := S'.Wire) (gradient n))
          let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
          Spectator.slice φ y = embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale (z (x ∘ Sum.inl)) (x ∘ Sum.inr)) →
          Spectator.slice (relabel e.symm (run unmask (relabel e φ))) y =
            embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale
              (z (x ∘ Sum.inl)-wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr))) ∧
        (∀ (φ : Ket (MaskPhaseWire n R.Wire S.Wire ⊕
          (Fin n ⊕ MaskPhasePrivate n R'.Wire S'.Wire))) (y : _ → Bool) (χ : Ket (Words n)),
          let e := maskFourierRoute n R.Wire S.Wire _
          let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (gradient n))
          let embed (ξ : Ket (Words n)) := tensor (cleanInput (A := Fin n) ξ) resources
          Spectator.slice φ y = embed χ →
          ∃ ξ, Spectator.slice (relabel e.symm
              (run (Inverse.compact prepare) (relabel e φ))) y = embed ξ) ∧
        (∀ (φ : Ket (MaskPhaseWire n R'.Wire S'.Wire ⊕
          (Fin n ⊕ MaskPhasePrivate n R.Wire S.Wire))) (y : _ → Bool) (χ : Ket (Words n)),
          let e := (maskFourierRoute n R'.Wire S'.Wire _).trans (maskFourierSwap n _ _)
          let resources := tensor (NativeBank.basis (fun _ : R'.Wire => false))
            (cleanInput (A := S'.Wire) (gradient n))
          let embed (ξ : Ket (Words n)) := tensor (cleanInput (A := Fin n) ξ) resources
          Spectator.slice φ y = embed χ →
          ∃ ξ, Spectator.slice (relabel e.symm
              (run (Inverse.compact unmask) (relabel e φ))) y = embed ξ) := by
  obtain ⟨C,E,A,B,P,U,G,H,prep⟩ := native_mask_fourier_prep_sector
  obtain ⟨C',E',A',B',P',U',G',H',un⟩ := native_mask_additive_unmask_sector
  refine ⟨C,E,A,B,P,U,G,H,C',E',A',B',P',U',G',H',fun n => ?_⟩
  obtain ⟨R,S,p,dp,_,wr,ws,act,pSector⟩ := prep n
  obtain ⟨R',S',q,dq,wr',ws',act',qSector⟩ := un n
  let e := maskFourierSwap n (MaskPhasePrivate n R'.Wire S'.Wire) (MaskPhasePrivate n R.Wire S.Wire)
  let placed := maskRouteStage (E := MaskPhasePrivate n R.Wire S.Wire) q
  let unmask := placed.map (Layer.rename e.toEmbedding)
  refine ⟨R,S,R',S',maskRouteStage p,unmask,?_,?_,wr,ws,wr',ws',?_,?_,?_,?_⟩
  · rw [maskRouteStage_depth]
    exact dp
  · change (List.map _ _).length ≤ _
    rw [List.length_map]
    exact (maskRouteStage_depth q).trans_le dq
  · intro φ y ψ
    dsimp only
    intro h
    rw [maskRouteStage_slice,h]
    exact (act ψ).1
  · intro φ y scale z ψ
    dsimp only
    intro h
    have comp (χ : Ket (MaskPhaseWire n R'.Wire S'.Wire ⊕
        (Fin n ⊕ MaskPhasePrivate n R.Wire S.Wire))) :
        relabel ((maskFourierRoute n R'.Wire S'.Wire _).trans e) χ =
          relabel e (relabel (maskFourierRoute n R'.Wire S'.Wire _) χ) := by
      funext x
      rfl
    have back (χ : Ket (MaskFourierSpine n ⊕
        (MaskPhasePrivate n R'.Wire S'.Wire ⊕ MaskPhasePrivate n R.Wire S.Wire))) :
        relabel ((maskFourierRoute n R'.Wire S'.Wire _).trans e).symm (relabel e χ) =
          relabel (maskFourierRoute n R'.Wire S'.Wire _).symm χ := by
      funext x
      simp [relabel,Function.comp_def]
    change Spectator.slice (relabel ((maskFourierRoute n R'.Wire S'.Wire _).trans e).symm
      (run unmask (relabel ((maskFourierRoute n R'.Wire S'.Wire _).trans e) φ))) y = _
    rw [comp,show unmask = _ from rfl,rename_run,back,maskRouteStage_slice,h]
    exact act' scale z ψ
  · intro φ y χ
    dsimp only
    intro h
    obtain ⟨ξ,act⟩ := (pSector χ).2
    refine ⟨ξ,?_⟩
    rw [maskRouteStage,mask_route_inverse_slice,h]
    exact act
  · intro φ y χ
    dsimp only
    intro h
    obtain ⟨ξ,act⟩ := (qSector χ).2
    refine ⟨ξ,?_⟩
    have layout : unmask = (parallel q ([] : Program (Fin n ⊕ MaskPhasePrivate n R.Wire S.Wire))).map
        (Layer.rename ((maskFourierRoute n R'.Wire S'.Wire _).trans e).toEmbedding) := by
      dsimp only [unmask,placed,maskRouteStage]
      rw [Manuscript.Pair.map_rename_rename]
      rfl
    rw [layout,mask_route_inverse_slice,h]
    exact act

theorem native_mask_shared_fourier_stages_labels :
    ∃ C E A B P U G H C' E' A' B' P' U' G' H', ∀ n,
      ∃ (R S R' S' : Paper.Composition.Register)
        (prepare unmask : Program (MaskFourierSpine n ⊕
          (MaskPhasePrivate n R.Wire S.Wire ⊕ MaskPhasePrivate n R'.Wire S'.Wire))),
        depth prepare ≤ 1+2*maskProductDepth+Arithmetic.addDepth ∧
        depth unmask ≤ 4*(2*maskProductDepth+Arithmetic.addDepth) ∧
        Fintype.card R.Wire ≤ maskProductWork C E A B P U n ∧
        Fintype.card S.Wire ≤ Arithmetic.addWidth G H n ∧
        Fintype.card R'.Wire ≤ maskProductWork C' E' A' B' P' U' n ∧
        Fintype.card S'.Wire ≤ Arithmetic.addWidth G' H' n ∧
        (∀ (φ : Ket (MaskPhaseWire n R.Wire S.Wire ⊕
          (Fin n ⊕ MaskPhasePrivate n R'.Wire S'.Wire))) (y : _ → Bool) (ψ : Ket (Fin n)),
          let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (gradient n))
          let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
          Spectator.slice φ y = embed (tensor ψ (NativeBank.basis (fun _ : Fin n => false))) →
          Spectator.slice (relabel (maskFourierRoute n R.Wire S.Wire _).symm
            (run prepare (relabel (maskFourierRoute n R.Wire S.Wire _) φ))) y =
            embed (maskFourierLift n ψ)) ∧
        (∀ (φ : Ket (MaskPhaseWire n R'.Wire S'.Wire ⊕
          (Fin n ⊕ MaskPhasePrivate n R.Wire S.Wire))) (y : _ → Bool)
          (scale : ℂ) (z : (Fin n → Bool) → ZMod (2^n)) (ψ : Ket (Fin n)),
          let e := (maskFourierRoute n R'.Wire S'.Wire _).trans (maskFourierSwap n _ _)
          let resources := tensor (NativeBank.basis (fun _ : R'.Wire => false))
            (cleanInput (A := S'.Wire) (gradient n))
          let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
          Spectator.slice φ y = embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale (z (x ∘ Sum.inl)) (x ∘ Sum.inr)) →
          Spectator.slice (relabel e.symm (run unmask (relabel e φ))) y =
            embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale
              (z (x ∘ Sum.inl)-wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr))) := by
  obtain ⟨C,E,A,B,P,U,G,H,C',E',A',B',P',U',G',H',h⟩ :=
    native_mask_shared_fourier_stages_sector
  refine ⟨C,E,A,B,P,U,G,H,C',E',A',B',P',U',G',H',fun n => ?_⟩
  obtain ⟨R,S,R',S',p,q,dp,dq,wr,ws,wr',ws',hp,hq,_,_⟩ := h n
  exact ⟨R,S,R',S',p,q,dp,dq,wr,ws,wr',ws',hp,hq⟩

theorem native_mask_shared_fourier_stages :
    ∃ C E A B P U G H C' E' A' B' P' U' G' H', ∀ n,
      ∃ (R S R' S' : Paper.Composition.Register)
        (prepare unmask : Program (MaskFourierSpine n ⊕
          (MaskPhasePrivate n R.Wire S.Wire ⊕ MaskPhasePrivate n R'.Wire S'.Wire))),
        depth prepare ≤ 1+2*maskProductDepth+Arithmetic.addDepth ∧
        depth unmask ≤ 4*(2*maskProductDepth+Arithmetic.addDepth) ∧
        Fintype.card R.Wire ≤ maskProductWork C E A B P U n ∧
        Fintype.card S.Wire ≤ Arithmetic.addWidth G H n ∧
        Fintype.card R'.Wire ≤ maskProductWork C' E' A' B' P' U' n ∧
        Fintype.card S'.Wire ≤ Arithmetic.addWidth G' H' n ∧
        (∀ (φ : Ket (MaskPhaseWire n R.Wire S.Wire ⊕
          (Fin n ⊕ MaskPhasePrivate n R'.Wire S'.Wire))) (y : _ → Bool) (ψ : Ket (Fin n)),
          let resources := tensor (NativeBank.basis (fun _ : R.Wire => false))
            (cleanInput (A := S.Wire) (gradient n))
          let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
          Spectator.slice φ y = embed (tensor ψ (NativeBank.basis (fun _ : Fin n => false))) →
          Spectator.slice (relabel (maskFourierRoute n R.Wire S.Wire _).symm
            (run prepare (relabel (maskFourierRoute n R.Wire S.Wire _) φ))) y =
            embed (maskFourierLift n ψ)) ∧
        (∀ (φ : Ket (MaskPhaseWire n R'.Wire S'.Wire ⊕
          (Fin n ⊕ MaskPhasePrivate n R.Wire S.Wire))) (y : _ → Bool)
          (scale : ℂ) (z : ZMod (2^n)) (ψ : Ket (Fin n)),
          let e := (maskFourierRoute n R'.Wire S'.Wire _).trans (maskFourierSwap n _ _)
          let resources := tensor (NativeBank.basis (fun _ : R'.Wire => false))
            (cleanInput (A := S'.Wire) (gradient n))
          let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
          Spectator.slice φ y = embed (tensor ψ (wordCharacter n scale z)) →
          Spectator.slice (relabel e.symm (run unmask (relabel e φ))) y =
            embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale
              (z-wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr))) := by
  obtain ⟨C,E,A,B,P,U,G,H,C',E',A',B',P',U',G',H',h⟩ := native_mask_shared_fourier_stages_labels
  refine ⟨C,E,A,B,P,U,G,H,C',E',A',B',P',U',G',H',fun n => ?_⟩
  obtain ⟨R,S,R',S',p,q,dp,dq,wr,ws,wr',ws',hp,hq⟩ := h n
  exact ⟨R,S,R',S',p,q,dp,dq,wr,ws,wr',ws',hp,fun φ y scale z ψ => hq φ y scale (fun _ => z) ψ⟩

abbrev MaskWiredCore (n s : ℕ) (A R R₁ S₁ R₂ S₂ : Type) :=
  MaskMiddleWire n s A R ⊕ (MaskSampleSupport n R₁ S₁ ⊕ MaskSampleSupport n R₂ S₂)

instance maskWiredCoreDecidable (n s : ℕ) (A R R₁ S₁ R₂ S₂ : Type)
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] :
    DecidableEq (MaskWiredCore n s A R R₁ S₁ R₂ S₂) := by
  unfold MaskWiredCore
  infer_instance

/-- Use the quotient word as the masked input, and the two sample
characters as the supplied gradient and retained Fourier output. -/
def maskEstimatorSpine (n s : ℕ) (A R R₁ S₁ R₂ S₂ F U : Type) :
    (MaskFourierSpine n ⊕ (F ⊕ U)) ↪
      ((MaskWiredCore n s A R R₁ S₁ R₂ S₂ ⊕ Fin n) ⊕ (F ⊕ U)) where
  toFun
    | .inl (.inl (.inl i)) => .inl (.inl (.inl (.inl (.inr (.inl i)))))
    | .inl (.inl (.inr i)) => .inl (.inr i)
    | .inl (.inr (.inl i)) => .inl (.inl (.inr (.inr (.inr (.inr (.inl i))))))
    | .inl (.inr (.inr i)) => .inl (.inl (.inr (.inl (.inr (.inr (.inl i))))))
    | .inr i => .inr i
  inj' := by
    rintro (((i|i)|(i|i))|i) (((j|j)|(j|j))|j) h <;> cases h <;> rfl

/-- Assemble the routed Fourier stages around the estimator on one
physical register. In particular no new Fourier-word or gradient
bank is allocated by placing the outer stages. -/
def maskEstimatorWithFourier {n s : ℕ} {A R R₁ S₁ R₂ S₂ F U : Type}
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U]
    (prepare unmask : Program (MaskFourierSpine n ⊕ (F ⊕ U)))
    (middle : Program (MaskWiredCore n s A R R₁ S₁ R₂ S₂)) :
    Program ((MaskWiredCore n s A R R₁ S₁ R₂ S₂ ⊕ Fin n) ⊕ (F ⊕ U)) :=
  let ports := maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U
  Manuscript.Pair.placeProg ports prepare ++
    parallel (parallel middle ([] : Program (Fin n))) ([] : Program (F ⊕ U)) ++
    Manuscript.Pair.placeProg ports unmask

theorem maskEstimatorWithFourier_depth {n s : ℕ} {A R R₁ S₁ R₂ S₂ F U : Type}
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U]
    (prepare unmask : Program (MaskFourierSpine n ⊕ (F ⊕ U)))
    (middle : Program (MaskWiredCore n s A R R₁ S₁ R₂ S₂)) :
    depth (maskEstimatorWithFourier prepare unmask middle) =
      depth prepare + depth middle + depth unmask := by
  have middleDepth : depth
      (parallel (parallel middle ([] : Program (Fin n))) ([] : Program (F ⊕ U))) =
      depth middle := by
    rw [parallel_depth,parallel_depth]
    simp only [depth,List.length_nil,Nat.max_zero]
  dsimp only [maskEstimatorWithFourier]
  rw [show depth
    (Manuscript.Pair.placeProg (maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U) prepare ++
      parallel (parallel middle ([] : Program (Fin n))) ([] : Program (F ⊕ U)) ++
      Manuscript.Pair.placeProg (maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U) unmask) =
    depth (Manuscript.Pair.placeProg (maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U) prepare) +
      depth (parallel (parallel middle ([] : Program (Fin n))) ([] : Program (F ⊕ U))) +
      depth (Manuscript.Pair.placeProg (maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U) unmask) by
        simp [depth,Nat.add_assoc]]
  rw [middleDepth,Manuscript.Pair.placeProg_eq,Manuscript.Pair.placeProg_eq]
  simp [depth]


abbrev MaskRoutedWire (n s : ℕ) (A R R₁ S₁ R₂ S₂ F U : Type) :=
  (MaskWiredCore n s A R R₁ S₁ R₂ S₂ ⊕ Fin n) ⊕ (F ⊕ U)

/-- The placed stage reads and writes the same local slice as its
original program before the layout equivalence. -/
theorem mask_stage_placed_slice {I J V B : Type}
    [Fintype B] [DecidableEq V] [DecidableEq B] (e : I ⊕ J ≃ V)
    (ports : V ↪ B) (p : Program V) (φ : Ket B) (y : B → Bool) :
    let localInput : Ket (I ⊕ J) := fun w =>
      φ (Manuscript.Pair.glue ports (w ∘ e.symm) y)
    run (Manuscript.Pair.placeProg ports p) φ y =
      Spectator.slice (relabel e.symm (run p (relabel e localInput)))
        (y ∘ ports ∘ e ∘ Sum.inr) (y ∘ ports ∘ e ∘ Sum.inl) := by
  dsimp only
  rw [Manuscript.Pair.placeProg_apply]
  have h : relabel e (fun w : I ⊕ J → Bool =>
      φ (Manuscript.Pair.glue ports (w ∘ e.symm) y)) =
      fun w => φ (Manuscript.Pair.glue ports w y) := by
    funext w
    simp [relabel,Function.comp_def]
  rw [h]
  congr 1
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j <;> simp [Function.comp_def]

/-- At each fixed additive word and private work word, the middle of
the common program runs precisely the existing estimator sandwich. -/
theorem mask_estimator_middle_slice {n s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    [Fintype F] [Fintype U] [Fintype D]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U] [DecidableEq D]
    (p : Program (MaskWiredCore n s A R R₁ S₁ R₂ S₂))
    (φ : Ket (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D))
    (t : Fin n → Bool) (w : F ⊕ U → Bool) (d : D → Bool) :
    let slice (ξ : Ket (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D)) :=
      Spectator.slice (Spectator.slice (Spectator.slice ξ d) w) t
    slice (run (parallel (parallel (parallel p ([] : Program (Fin n)))
      ([] : Program (F ⊕ U))) ([] : Program D)) φ) =
      run p (slice φ) := by
  dsimp only
  rw [Spectator.parallel_slice,Spectator.parallel_slice,Spectator.parallel_slice]

/-- Transport the Fourier preparation to the same chart used by the
middle-slice formula. The additive word and all other spectator bits
remain fixed during this preparation. -/
theorem mask_with_fourier_prepare_coefficient {n s : ℕ}
    {A R R₁ S₁ R₂ S₂ P Q U : Type}
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype P] [Fintype Q] [Fintype U]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq P] [DecidableEq Q] [DecidableEq U]
    (prepare : Program (MaskFourierSpine n ⊕ (MaskPhasePrivate n P Q ⊕ U)))
    (φ : Ket (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ (MaskPhasePrivate n P Q) U))
    (y : _ → Bool) (ψ : Ket (Fin n)) :
    let ports := maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ (MaskPhasePrivate n P Q) U
    let e := maskFourierRoute n P Q U
    let w := y ∘ ports ∘ e
    let localInput : Ket (MaskPhaseWire n P Q ⊕ (Fin n ⊕ U)) := fun b =>
      φ (Manuscript.Pair.glue ports (b ∘ e.symm) y)
    let resources := tensor (NativeBank.basis (fun _ : P => false))
      (cleanInput (A := Q) (gradient n))
    let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
    let input := embed (tensor ψ (NativeBank.basis (fun _ : Fin n => false)))
    let output := embed (maskFourierLift n ψ)
    (Spectator.slice localInput (w ∘ Sum.inr) = input →
      Spectator.slice (relabel e.symm (run prepare (relabel e localInput)))
        (w ∘ Sum.inr) = output) →
    Spectator.slice localInput (w ∘ Sum.inr) = input →
    run (Manuscript.Pair.placeProg ports prepare) φ y = output (w ∘ Sum.inl) := by
  dsimp only
  intro act h
  rw [mask_stage_placed_slice (maskFourierRoute n P Q U)]
  exact congrFun (act h) _

/-- Apply the physical preparation to a pointwise prefix factor in the
preparation chart. This also handles a zero spectator coefficient,
including failed private-work tests. -/
theorem mask_with_fourier_prepare_basis_prefix {n s : ℕ}
    {A R R₁ S₁ R₂ S₂ P Q U : Type}
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype P] [Fintype Q] [Fintype U]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq P] [DecidableEq Q] [DecidableEq U]
    (prepare : Program (MaskFourierSpine n ⊕ (MaskPhasePrivate n P Q ⊕ U)))
    (φ : Ket (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ (MaskPhasePrivate n P Q) U))
    (y : _ → Bool) (z : Fin n → Bool) (c : ℂ) :
    let ports := maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ (MaskPhasePrivate n P Q) U
    let e := maskFourierRoute n P Q U
    let w := y ∘ ports ∘ e
    let localInput : Ket (MaskPhaseWire n P Q ⊕ (Fin n ⊕ U)) := fun b =>
      φ (Manuscript.Pair.glue ports (b ∘ e.symm) y)
    let resources := tensor (NativeBank.basis (fun _ : P => false))
      (cleanInput (A := Q) (gradient n))
    let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
    let blank := NativeBank.basis (fun _ : Fin n => false)
    let ψ := c • NativeBank.basis z
    (Spectator.slice localInput (w ∘ Sum.inr) = embed (tensor ψ blank) →
      Spectator.slice (relabel e.symm (run prepare (relabel e localInput)))
        (w ∘ Sum.inr) = embed (maskFourierLift n ψ)) →
    (∀ x, φ (Manuscript.Pair.glue ports (Sum.elim x (w ∘ Sum.inr) ∘ e.symm) y) =
      c * embed (tensor (NativeBank.basis z) blank) x) →
    run (Manuscript.Pair.placeProg ports prepare) φ y =
      c * embed (tensor (NativeBank.basis z)
        (wordCharacter n (Slots.scale^n) (wordResidue (wordValue z)))) (w ∘ Sum.inl) := by
  dsimp only
  intro act h
  have act' := mask_with_fourier_prepare_coefficient prepare φ y
    (c • NativeBank.basis z) act
  rw [act']
  · simp only [tensor,cleanInput,maskFourierLift,Pi.smul_apply,smul_eq_mul]
    split <;> split <;> simp_all [NativeBank.basis] <;> ring
  · funext x
    rw [Spectator.slice,h]
    simp only [tensor,cleanInput,Pi.smul_apply,smul_eq_mul]
    split <;> split <;> simp_all <;> ring

/-- Replace only the character in a sample support word. -/
def maskSupportCharacterWord {n : ℕ} {R S : Type}
    (w : MaskSampleSupport n R S → Bool) (v : Fin n → Bool) :
    MaskSampleSupport n R S → Bool
  | .inr (.inr (.inl i)) => v i
  | i => w i

theorem mask_support_character_word_apply {n : ℕ} {R S : Type} [Fintype S]
    [DecidableEq R] (w : MaskSampleSupport n R S → Bool) (v : Fin n → Bool)
    (a : Fin n → Bool) (scale : ℂ) (z : ZMod (2^n)) :
    maskSampleSupportKet n R S scale z a (maskSupportCharacterWord w v) =
      cleanInput (A := Fin n) (NativeBank.basis a) (w ∘ Sum.inl) *
      (NativeBank.basis (fun _ : R => false) (w ∘ Sum.inr ∘ Sum.inl) *
        cleanInput (A := S) (wordCharacter n scale z) (Sum.elim v
          (w ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr))) := by
  rfl

/-- A preparation slice replaces the quotient word, Fourier word, and
gradient in the physical estimator. The additive word and all other
core coordinates are read from the spectator test. -/
theorem mask_prepare_core_coordinates (n s : ℕ)
    (A R R₁ S₁ R₂ S₂ P Q U : Type) [DecidableEq A] [DecidableEq R]
    [DecidableEq R₁] [DecidableEq S₁] [DecidableEq R₂] [DecidableEq S₂]
    [DecidableEq P] [DecidableEq Q] [DecidableEq U]
    (y : MaskRoutedWire n s A R R₁ S₁ R₂ S₂ (MaskPhasePrivate n P Q) U → Bool)
    (x : MaskPhaseWire n P Q → Bool) :
    let ports := maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ (MaskPhasePrivate n P Q) U
    let e := maskFourierRoute n P Q U
    let b := Manuscript.Pair.glue ports (Sum.elim x (y ∘ ports ∘ e ∘ Sum.inr) ∘ e.symm) y
    (∀ i : MaskMiddleWire n s A R, b (.inl (.inl (.inl i))) =
      (match i with | .inl (.inr (.inl j)) => x (.inl (.inl (.inl j)))
                    | i => y (.inl (.inl (.inl i))))) ∧
    (∀ i : MaskSampleSupport n R₁ S₁,
      b (.inl (.inl (.inr (.inl i)))) =
        maskSupportCharacterWord (fun j => y (.inl (.inl (.inr (.inl j)))))
          (fun j => x (.inr (.inr (.inl j)))) i) ∧
    (∀ i : MaskSampleSupport n R₂ S₂,
      b (.inl (.inl (.inr (.inr i)))) =
        maskSupportCharacterWord (fun j => y (.inl (.inl (.inr (.inr j)))))
          (fun j => x (.inl (.inl (.inr j)))) i) ∧
    (∀ i : Fin n, b (.inl (.inr i)) = y (.inl (.inr i))) ∧
    (∀ j : MaskPhasePrivate n P Q, b (.inr (.inl j)) =
      (match j with
      | .inl i => x (.inl (.inr i))
      | .inr (.inl i) => x (.inr (.inl i))
      | .inr (.inr i) => x (.inr (.inr (.inr i))))) ∧
    (∀ j : U, b (.inr (.inr j)) = y (.inr (.inr j))) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    rcases i with ((i|i)|(i|i))|i
    all_goals first
      | change Manuscript.Pair.glue _ _ _ ((maskEstimatorSpine n s A R R₁ S₁ R₂ S₂
          (MaskPhasePrivate n P Q) U) (.inl (.inl (.inl i)))) = _
        rw [Manuscript.Pair.glue_e]
        rfl
      | apply Manuscript.Pair.glue_out
        rintro ⟨(((j|j)|(j|j))|j),hj⟩ <;> cases hj
  · intro i
    rcases i with (i|i)|(i|(i|i))
    all_goals first
      | change Manuscript.Pair.glue _ _ _ ((maskEstimatorSpine n s A R R₁ S₁ R₂ S₂
          (MaskPhasePrivate n P Q) U) (.inl (.inr (.inr i)))) = _
        rw [Manuscript.Pair.glue_e]
        rfl
      | apply Manuscript.Pair.glue_out
        rintro ⟨(((j|j)|(j|j))|j),hj⟩ <;> cases hj
  · intro i
    rcases i with (i|i)|(i|(i|i))
    all_goals first
      | change Manuscript.Pair.glue _ _ _ ((maskEstimatorSpine n s A R R₁ S₁ R₂ S₂
          (MaskPhasePrivate n P Q) U) (.inl (.inr (.inl i)))) = _
        rw [Manuscript.Pair.glue_e]
        rfl
      | apply Manuscript.Pair.glue_out
        rintro ⟨(((j|j)|(j|j))|j),hj⟩ <;> cases hj
  · intro i
    change Manuscript.Pair.glue _ _ _ ((maskEstimatorSpine n s A R R₁ S₁ R₂ S₂
      (MaskPhasePrivate n P Q) U) (.inl (.inl (.inr i)))) = _
    rw [Manuscript.Pair.glue_e]
    rfl
  · intro j
    change Manuscript.Pair.glue _ _ _ ((maskEstimatorSpine n s A R R₁ S₁ R₂ S₂
      (MaskPhasePrivate n P Q) U) (.inr (.inl j))) = _
    rw [Manuscript.Pair.glue_e]
    rcases j with j|(j|j) <;> rfl
  · intro j
    change Manuscript.Pair.glue _ _ _ ((maskEstimatorSpine n s A R R₁ S₁ R₂ S₂
      (MaskPhasePrivate n P Q) U) (.inr (.inr j))) = _
    rw [Manuscript.Pair.glue_e]
    rfl

/-- In the actual unmasking chart, varying the active local word
replaces exactly the two retained character words in the sandwich
core. Its estimator data and all other sample wires are fixed. -/
theorem mask_unmask_core_resource_coordinates (n s : ℕ)
    (A R R₁ S₁ R₂ S₂ P Q F : Type) [DecidableEq A] [DecidableEq R]
    [DecidableEq R₁] [DecidableEq S₁] [DecidableEq R₂] [DecidableEq S₂]
    [DecidableEq P] [DecidableEq Q] [DecidableEq F]
    (y : MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F (MaskPhasePrivate n P Q) → Bool)
    (x : MaskPhaseWire n P Q → Bool) :
    let ports := maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F (MaskPhasePrivate n P Q)
    let e := (maskFourierRoute n P Q F).trans (maskFourierSwap n _ _)
    let b := Manuscript.Pair.glue ports (Sum.elim x (y ∘ ports ∘ e ∘ Sum.inr) ∘ e.symm) y
    (∀ i : MaskMiddleWire n s A R, b (.inl (.inl (.inl i))) = y (.inl (.inl (.inl i)))) ∧
    (∀ i : MaskSampleSupport n R₁ S₁,
      b (.inl (.inl (.inr (.inl i)))) =
        maskSupportCharacterWord (fun j => y (.inl (.inl (.inr (.inl j)))))
          (fun j => x (.inr (.inr (.inl j)))) i) ∧
    (∀ i : MaskSampleSupport n R₂ S₂,
      b (.inl (.inl (.inr (.inr i)))) =
        maskSupportCharacterWord (fun j => y (.inl (.inl (.inr (.inr j)))))
          (fun j => x (.inl (.inl (.inr j)))) i) ∧
    (∀ i : Fin n, b (.inl (.inr i)) = x (.inl (.inl (.inl i)))) ∧
    (∀ j : MaskPhasePrivate n P Q, b (.inr (.inr j)) =
      (match j with
      | .inl i => x (.inl (.inr i))
      | .inr (.inl i) => x (.inr (.inl i))
      | .inr (.inr i) => x (.inr (.inr (.inr i))))) ∧
    (∀ j : F, b (.inr (.inl j)) = y (.inr (.inl j))) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    rcases i with ((i|i)|(i|i))|i
    · apply Manuscript.Pair.glue_out
      rintro ⟨(((j|j)|(j|j))|j),hj⟩ <;> cases hj
    · apply Manuscript.Pair.glue_out
      rintro ⟨(((j|j)|(j|j))|j),hj⟩ <;> cases hj
    · change Manuscript.Pair.glue _ _ _ ((maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F
        (MaskPhasePrivate n P Q)) (.inl (.inl (.inl i)))) = _
      rw [Manuscript.Pair.glue_e]
      rfl
    · apply Manuscript.Pair.glue_out
      rintro ⟨(((j|j)|(j|j))|j),hj⟩ <;> cases hj
    · apply Manuscript.Pair.glue_out
      rintro ⟨(((j|j)|(j|j))|j),hj⟩ <;> cases hj
  · intro i
    rcases i with (i|i)|(i|(i|i))
    all_goals first
      | change Manuscript.Pair.glue _ _ _ ((maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F
          (MaskPhasePrivate n P Q)) (.inl (.inr (.inr i)))) = _
        rw [Manuscript.Pair.glue_e]
        rfl
      | apply Manuscript.Pair.glue_out
        rintro ⟨(((j|j)|(j|j))|j),hj⟩ <;> cases hj
  · intro i
    rcases i with (i|i)|(i|(i|i))
    all_goals first
      | change Manuscript.Pair.glue _ _ _ ((maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F
          (MaskPhasePrivate n P Q)) (.inl (.inr (.inl i)))) = _
        rw [Manuscript.Pair.glue_e]
        rfl
      | apply Manuscript.Pair.glue_out
        rintro ⟨(((j|j)|(j|j))|j),hj⟩ <;> cases hj
  · intro i
    change Manuscript.Pair.glue _ _ _ ((maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F
      (MaskPhasePrivate n P Q)) (.inl (.inl (.inr i)))) = _
    rw [Manuscript.Pair.glue_e]
    rfl
  · intro j
    change Manuscript.Pair.glue _ _ _ ((maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F
      (MaskPhasePrivate n P Q)) (.inr (.inr j))) = _
    rw [Manuscript.Pair.glue_e]
    rcases j with j|(j|j) <;> rfl
  · intro j
    change Manuscript.Pair.glue _ _ _ ((maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F
      (MaskPhasePrivate n P Q)) (.inr (.inl j))) = _
    rw [Manuscript.Pair.glue_e]
    rfl

/-- Transport the unmasking action into the actual common estimator
layout, including the idle additive-adder work. The local input is a
slice of the state after the placed sandwich. -/
theorem mask_with_fourier_unmask_coefficient_labels {n s : ℕ}
    {A R R₁ S₁ R₂ S₂ R' S' F D : Type}
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype R'] [Fintype S'] [Fintype F] [Fintype D]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq R'] [DecidableEq S']
    [DecidableEq F] [DecidableEq D]
    (prepare unmask : Program (MaskFourierSpine n ⊕ (F ⊕ MaskPhasePrivate n R' S')))
    (middle : Program (MaskWiredCore n s A R R₁ S₁ R₂ S₂))
    (φ : Ket (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F (MaskPhasePrivate n R' S') ⊕ D))
    (y : _ → Bool) (ψ : Ket (Fin n)) (scale : ℂ) (z : (Fin n → Bool) → ZMod (2^n)) :
    let ports := maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F (MaskPhasePrivate n R' S')
    let e := (maskFourierRoute n R' S' F).trans (maskFourierSwap n _ _)
    let w := y ∘ Sum.inl ∘ ports ∘ e
    let W := (MaskWiredCore n s A R R₁ S₁ R₂ S₂ ⊕ Fin n) ⊕ (F ⊕ MaskPhasePrivate n R' S')
    let ψpre : Ket W := run (Manuscript.Pair.placeProg ports prepare)
      (Spectator.slice φ (y ∘ Sum.inr))
    let ψmid : Ket W := fun b =>
      let privateWord := b ∘ Sum.inr
      let additiveWord := b ∘ Sum.inl ∘ Sum.inr
      let coreWord := b ∘ Sum.inl ∘ Sum.inl
      run middle (Spectator.slice (Spectator.slice ψpre privateWord) additiveWord) coreWord
    let localInput : Ket (MaskPhaseWire n R' S' ⊕ (Fin n ⊕ F)) := fun b =>
      ψmid (Manuscript.Pair.glue ports (b ∘ e.symm) (y ∘ Sum.inl))
    let resources := tensor (NativeBank.basis (fun _ : R' => false))
      (cleanInput (A := S') (gradient n))
    let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
    let wspec := w ∘ Sum.inr
    let wlocal := w ∘ Sum.inl
    let input := embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale (z (x ∘ Sum.inl)) (x ∘ Sum.inr))
    let output := embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale
      (z (x ∘ Sum.inl)-wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr))
    (Spectator.slice localInput wspec = input →
      Spectator.slice (relabel e.symm (run unmask (relabel e localInput))) wspec = output) →
    Spectator.slice localInput wspec = input →
    run (parallel (maskEstimatorWithFourier prepare unmask middle) ([] : Program D)) φ y =
      output wlocal := by
  dsimp only
  intro act h
  have split : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by
    funext j
    cases j <;> rfl
  conv_lhs => rw [← split]
  change Spectator.slice (run (parallel _ []) φ) (y ∘ Sum.inr) (y ∘ Sum.inl) = _
  rw [Spectator.parallel_slice,maskEstimatorWithFourier,run_append,run_append]
  rw [mask_stage_placed_slice ((maskFourierRoute n R' S' F).trans (maskFourierSwap n _ _))]
  have middle_eq (χ : Ket (((MaskWiredCore n s A R R₁ S₁ R₂ S₂ ⊕ Fin n) ⊕
      (F ⊕ MaskPhasePrivate n R' S')))) :
      run (parallel (parallel middle ([] : Program (Fin n)))
        ([] : Program (F ⊕ MaskPhasePrivate n R' S'))) χ =
      fun b => run middle
        (Spectator.slice (Spectator.slice χ (b ∘ Sum.inr)) (b ∘ Sum.inl ∘ Sum.inr))
        (b ∘ Sum.inl ∘ Sum.inl) := by
    funext b
    have split' : Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inl)
        (b ∘ Sum.inl ∘ Sum.inr)) (b ∘ Sum.inr) = b := by
      funext i
      rcases i with (i|i)|i <;> rfl
    conv_lhs => rw [← split']
    change Spectator.slice (Spectator.slice (run _ χ) (b ∘ Sum.inr))
      (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inl ∘ Sum.inl) = _
    rw [Spectator.parallel_slice,Spectator.parallel_slice]
  rw [middle_eq]
  exact congrFun (act h) _

theorem mask_with_fourier_unmask_coefficient {n s : ℕ}
    {A R R₁ S₁ R₂ S₂ R' S' F D : Type}
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype R'] [Fintype S'] [Fintype F] [Fintype D]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq R'] [DecidableEq S']
    [DecidableEq F] [DecidableEq D]
    (prepare unmask : Program (MaskFourierSpine n ⊕ (F ⊕ MaskPhasePrivate n R' S')))
    (middle : Program (MaskWiredCore n s A R R₁ S₁ R₂ S₂))
    (φ : Ket (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F (MaskPhasePrivate n R' S') ⊕ D))
    (y : _ → Bool) (ψ : Ket (Fin n)) (scale : ℂ) (z : ZMod (2^n)) :
    let ports := maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F (MaskPhasePrivate n R' S')
    let e := (maskFourierRoute n R' S' F).trans (maskFourierSwap n _ _)
    let w := y ∘ Sum.inl ∘ ports ∘ e
    let W := (MaskWiredCore n s A R R₁ S₁ R₂ S₂ ⊕ Fin n) ⊕ (F ⊕ MaskPhasePrivate n R' S')
    let ψpre : Ket W := run (Manuscript.Pair.placeProg ports prepare)
      (Spectator.slice φ (y ∘ Sum.inr))
    let ψmid : Ket W := fun b =>
      let privateWord := b ∘ Sum.inr
      let additiveWord := b ∘ Sum.inl ∘ Sum.inr
      let coreWord := b ∘ Sum.inl ∘ Sum.inl
      run middle (Spectator.slice (Spectator.slice ψpre privateWord) additiveWord) coreWord
    let localInput : Ket (MaskPhaseWire n R' S' ⊕ (Fin n ⊕ F)) := fun b =>
      ψmid (Manuscript.Pair.glue ports (b ∘ e.symm) (y ∘ Sum.inl))
    let resources := tensor (NativeBank.basis (fun _ : R' => false))
      (cleanInput (A := S') (gradient n))
    let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
    let wspec := w ∘ Sum.inr
    let wlocal := w ∘ Sum.inl
    let input := embed (tensor ψ (wordCharacter n scale z))
    let output := embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale
      (z-wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr))
    (Spectator.slice localInput wspec = input →
      Spectator.slice (relabel e.symm (run unmask (relabel e localInput))) wspec = output) →
    Spectator.slice localInput wspec = input →
    run (parallel (maskEstimatorWithFourier prepare unmask middle) ([] : Program D)) φ y =
      output wlocal := by
  exact mask_with_fourier_unmask_coefficient_labels prepare unmask middle φ y ψ scale (fun _ => z)

/-- The routed layout adds one additive-mask word and the private
work of the outer stages to the existing masked estimator. -/
theorem maskRoutedWire_width (n s : ℕ) (A R R₁ S₁ R₂ S₂ F U D : Type)
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype F] [Fintype U] [Fintype D] :
    Fintype.card (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D) =
      Fintype.card (MaskWiredCore n s A R R₁ S₁ R₂ S₂) + n +
        Fintype.card F + Fintype.card U + Fintype.card D := by
  simp only [MaskRoutedWire,Fintype.card_sum,Fintype.card_fin,Nat.add_assoc]

/-- Put the additive mask and quotient word directly on the two
classical spine words, with a separate adder work bank. -/
def maskAdditivePorts (n s : ℕ) (A R R₁ S₁ R₂ S₂ F U D : Type) :
    (Words n ⊕ D) ↪ (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D) where
  toFun
    | .inl (.inl i) => .inl (.inl (.inr i))
    | .inl (.inr i) => .inl (.inl (.inl (.inl (.inl (.inr (.inl i))))))
    | .inr i => .inr i
  inj' := by
    rintro ((i|i)|i) ((j|j)|j) h <;> cases h <;> rfl

/-- Place the physical additive-mask preparation on the estimator's
quotient word. The claim is slice-wise on the ambient ket, so all of
the Fourier, gradient and transcript wires may remain entangled. -/
theorem native_mask_routed_additive :
    ∃ C E, ∀ {A R R₁ S₁ R₂ S₂ F U : Type}
      [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
      [Fintype F] [Fintype U]
      [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
      [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U]
      (n s : ℕ), ∃ (D : Paper.Composition.Register)
        (p : Program (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D.Wire)),
        depth p ≤ 1+Arithmetic.addDepth ∧
        Fintype.card (Words n ⊕ D.Wire) ≤ Arithmetic.addWidth C E n ∧
        ∀ (φ : Ket (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D.Wire))
          (y : _ → Bool) (ψ : Ket (Fin n)),
          let ports := maskAdditivePorts n s A R R₁ S₁ R₂ S₂ F U D.Wire
          (fun a => φ (Manuscript.Pair.glue ports a y)) =
            cleanInput (A := D.Wire) (tensor (NativeBank.basis (fun _ : Fin n => false)) ψ) →
          run p φ y = cleanInput (A := D.Wire) (maskedAdditiveInput n ψ) (y ∘ ports) := by
  obtain ⟨C,E,h⟩ := native_mask_additive_superposition
  refine ⟨C,E,?_⟩
  intro A R R₁ S₁ R₂ S₂ F U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n s
  obtain ⟨D,p,d,_,w,act⟩ := h n
  let ports := maskAdditivePorts n s A R R₁ S₁ R₂ S₂ F U D.Wire
  refine ⟨D,Manuscript.Pair.placeProg ports p,?_,w,?_⟩
  · rw [Manuscript.Pair.placeProg_eq]
    simpa [depth] using d
  intro φ y ψ
  dsimp only
  intro boundary
  rw [Manuscript.Pair.placeProg_apply,boundary,(act ψ).1]


/-- Duplicate the retained odd mask coherently into the second sample
bank. Both copies are erased by the compact inverse on this image. -/
theorem native_mask_duplicate_odd (n : ℕ) :
    ∃ p : Program (Words (n+1)), depth p ≤ 5 ∧
      let blank := NativeBank.basis (fun _ : Fin (n+1) => false)
      let state : Ket (Words (n+1)) := fun x =>
        if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet n (x ∘ Sum.inl) else 0
      run p (tensor blank blank) = state ∧
      run (Inverse.compact p) state = tensor blank blank := by
  let prep := parallel (oddMaskPrep n) ([] : Program (Fin (n+1)))
  let p := prep ++ [Seed.Native.copy]
  have dp : depth p ≤ 5 := by
    have d : depth prep = 4 := by
      rw [parallel_depth,(oddMaskPrep_action n).1]
      rfl
    change prep.length+1 ≤ 5
    exact Nat.le_of_eq (congrArg (· + 1) d)
  refine ⟨p,dp,?_⟩
  dsimp only
  have act : run p (tensor (NativeBank.basis (fun _ : Fin (n+1) => false))
      (NativeBank.basis (fun _ : Fin (n+1) => false))) =
      fun x => if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet n (x ∘ Sum.inl) else 0 := by
    rw [show p = prep ++ [Seed.Native.copy] from rfl,run_append,show prep = _ from rfl,
      parallel_run,run_nil,(oddMaskPrep_action n).2.1,run_singleton,Seed.Native.copy]
    funext x
    rw [Scatter.layer_act]
    have zero : Scatter.copyWord some x ∘ Sum.inr = (fun _ => false) ↔
        x ∘ Sum.inl = x ∘ Sum.inr := by
      constructor
      · intro h
        funext i
        have atBit := congrFun h i
        change xor (x (.inr i)) (x (.inl i)) = false at atBit
        change x (.inl i) = x (.inr i)
        exact Eq.symm (by simpa using atBit)
      · intro h
        funext i
        have atBit := congrFun h i
        change x (.inl i) = x (.inr i) at atBit
        change xor (x (.inr i)) (x (.inl i)) = false
        rw [atBit]
        cases x (.inr i) <;> rfl
    simp [tensor,NativeBank.basis,zero,show Scatter.copyWord some x ∘ Sum.inl = x ∘ Sum.inl from rfl]
  exact ⟨act, by rw [← act,Inverse.compact_cancel]⟩

/-- The state actually presented to the two sample masks is the
coherent sum of equally labelled computational words. -/
theorem native_mask_duplicate_odd_expansion (n : ℕ) :
    ∃ p : Program (Words (n+1)), depth p ≤ 5 ∧
      run p (tensor (NativeBank.basis (fun _ => false)) (NativeBank.basis (fun _ => false))) =
        ∑ a : Fin (n+1) → Bool, oddMaskKet n a • tensor (NativeBank.basis a) (NativeBank.basis a) := by
  obtain ⟨p,d,h,_⟩ := native_mask_duplicate_odd n
  refine ⟨p,d,?_⟩
  rw [h]
  funext w
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tensor,NativeBank.basis]
  rw [Finset.sum_eq_single (w ∘ Sum.inl)]
  · by_cases eq : w ∘ Sum.inl = w ∘ Sum.inr <;> simp [eq,Ne.symm]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The mask words prepared on the two physical copies are indexed by
exactly the units used in the estimator sum. -/
def maskUnitWordEquiv (k : ℕ) :
    (ZMod (4*2^k))ˣ ≃ {w : Fin (k+2) → Bool // w 0 = true} := by
  let e := maskModulusLayout k
  let enc (a : (ZMod (4*2^k))ˣ) :=
    wordEquiv (k+2) (BitVec.ofNat (k+2) (e.symm a.val).val)
  have decode (a : (ZMod (4*2^k))ˣ) : wordResidue (wordValue (enc a)) = e.symm a.val := by
    change wordResidue ((wordEquiv (k+2)).symm (wordEquiv (k+2) _)) = _
    rw [Equiv.symm_apply_apply]
    have hv : (BitVec.ofNat (k+2) (e.symm a.val).val).toNat = (e.symm a.val).val :=
      Nat.mod_eq_of_lt (ZMod.val_lt _)
    rw [wordResidue,hv,ZMod.natCast_zmod_val]
  have low (w : Fin (k+2) → Bool) : (wordValue w).getLsbD 0 = w 0 :=
    congrFun ((wordEquiv (k+2)).apply_symm_apply w) 0
  have odd (a : (ZMod (4*2^k))ˣ) : enc a 0 = true := by
    rw [← low (enc a),← mask_unit_iff_oddBit,decode]
    exact a.isUnit.map e.symm.toMonoidHom
  apply Equiv.ofBijective (fun a => (⟨enc a,odd a⟩ : {w : Fin (k+2) → Bool // w 0 = true}))
  constructor
  · intro a b eq
    apply Units.ext
    apply e.symm.injective
    rw [← decode,← decode]
    exact congrArg (fun w => wordResidue (wordValue w)) (congrArg Subtype.val eq)
  · rintro ⟨w,hw⟩
    have unit : IsUnit (wordResidue (wordValue w)) :=
      (mask_unit_iff_oddBit (k+1) _).2 ((low w).trans hw)
    obtain ⟨a,ha⟩ := unit.map e.toMonoidHom
    refine ⟨a,Subtype.ext ?_⟩
    apply (wordEquiv (k+2)).symm.injective
    apply mask_wordResidue_injective
    change wordResidue (wordValue (enc a)) = _
    rw [decode,ha]
    exact e.symm_apply_apply _

private theorem mask_duplicate_unit_coefficient (k : ℕ) (ag af : Fin (k+2) → Bool) :
    (∑ a : (ZMod (4*2^k))ˣ, Slots.scale^(k+1) *
        (NativeBank.basis (maskUnitWordEquiv k a).val ag *
          NativeBank.basis (maskUnitWordEquiv k a).val af)) =
        if ag = af then oddMaskKet (k+1) ag else 0 := by
  by_cases odd : ag 0 = true
  · let a := (maskUnitWordEquiv k).symm ⟨ag,odd⟩
    have ha : (maskUnitWordEquiv k a).val = ag :=
      congrArg Subtype.val ((maskUnitWordEquiv k).apply_symm_apply _)
    rw [Finset.sum_eq_single a]
    · by_cases eq : ag = af
      · have ho : af 0 = true := (congrFun eq 0).symm.trans odd
        simp [NativeBank.basis,ha,oddMaskKet,odd,ho,eq,Ne.symm]
      · simp [NativeBank.basis,ha,oddMaskKet,odd,eq,Ne.symm]
    · intro b _ hba
      have ne : ag ≠ (maskUnitWordEquiv k b).val := by
        intro eq
        exact hba ((maskUnitWordEquiv k).injective (Subtype.ext (eq.symm.trans ha.symm)))
      simp [NativeBank.basis,ne]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [oddMaskKet,odd]
    · intro a _
      have ne : ag ≠ (maskUnitWordEquiv k a).val := by
        intro eq
        exact odd ((congrFun eq 0).trans (maskUnitWordEquiv k a).property)
      simp [NativeBank.basis,ne]

theorem native_mask_duplicate_units (k : ℕ) :
    ∃ p : Program (Words (k+2)), depth p ≤ 5 ∧
      run p (tensor (NativeBank.basis (fun _ => false)) (NativeBank.basis (fun _ => false))) =
        ∑ a : (ZMod (4*2^k))ˣ, Slots.scale^(k+1) •
          tensor (NativeBank.basis (maskUnitWordEquiv k a).val)
            (NativeBank.basis (maskUnitWordEquiv k a).val) := by
  obtain ⟨p,d,h,_⟩ := native_mask_duplicate_odd (k+1)
  refine ⟨p,d,?_⟩
  rw [h]
  funext w
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tensor] using
    (mask_duplicate_unit_coefficient k (w ∘ Sum.inl) (w ∘ Sum.inr)).symm

/-- The expected prepared sandwich input on the core, evaluated without
a sum. The two retained mask words share the same odd-mask coefficient. -/
theorem mask_prepared_core_sum (k s : ℕ) {A R R₁ S₁ R₂ S₂ : Type}
    [Fintype A] [Fintype R] [Fintype S₁] [Fintype S₂]
    [DecidableEq R₁] [DecidableEq R₂]
    (z : Fin (k+2) → Bool) (v : MaskWiredCore (k+2) s A R R₁ S₁ R₂ S₂ → Bool) :
    let n := k+2
    let zero := NativeBank.basis (fun _ : Transcript n s => false)
    let raw := maskEstimatorBoundary n s A R zero zero (Sum.elim z (fun _ : Unit => false))
    let g := v ∘ Sum.inr ∘ Sum.inl
    let f := v ∘ Sum.inr ∘ Sum.inr
    let ag := g ∘ Sum.inl ∘ Sum.inl
    let af := f ∘ Sum.inl ∘ Sum.inl
    let clean (B C : Type) [Fintype C] [DecidableEq B]
        (w : MaskSampleSupport n B C → Bool) (l : ZMod (2^n)) :=
      (if ∀ i : Fin n, w (.inl (.inr i)) = false then 1 else 0) *
        (NativeBank.basis (fun _ : B => false) (w ∘ Sum.inr ∘ Sum.inl) *
          cleanInput (A := C) (wordCharacter n (Slots.scale^n) l) (w ∘ Sum.inr ∘ Sum.inr))
    (∑ a : (ZMod (4*2^k))ˣ, Slots.scale^(k+1) *
      tensor raw (tensor (maskSampleSupportKet n R₁ S₁ (Slots.scale^n) (-1) (maskUnitWordEquiv k a).val)
        (maskSampleSupportKet n R₂ S₂ (Slots.scale^n) (wordResidue (wordValue z))
          (maskUnitWordEquiv k a).val)) v) =
    (raw (v ∘ Sum.inl) * (clean R₁ S₁ g (-1) * clean R₂ S₂ f (wordResidue (wordValue z)))) *
      (if ag = af then oddMaskKet (k+1) ag else 0) := by
  dsimp only
  -- The unit-indexed sum can also be evaluated directly at the two mask words.
  let ag := v ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
  let af := v ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl
  have coeff := mask_duplicate_unit_coefficient k ag af
  simp only [ag,af,Function.comp_def] at coeff ⊢
  rw [← coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [tensor,maskSampleSupportKet,cleanInput]
  split <;> split <;> simp_all [ag,af,Function.comp_def] <;> ring

/-- The two-bit odd preparation retains two different mask sectors
even when every other register is clean. -/
theorem mask_duplicate_odd_two_sectors :
    ∃ p : Program (Words 2), depth p ≤ 5 ∧
      ∀ a : Fin 2 → Bool, a 0 = true →
        run p (tensor (NativeBank.basis (fun _ => false)) (NativeBank.basis (fun _ => false)))
          (Sum.elim a a) = Slots.scale := by
  obtain ⟨p,d,h,_⟩ := native_mask_duplicate_odd 1
  refine ⟨p,d,fun a ha => ?_⟩
  rw [h]
  change (if a = a then oddMaskKet 1 a else 0) = _
  simp [oddMaskKet,ha]

/-- At two distinct additive words of nonzero weight, the retained
characters before unmasking cannot have a single Fourier label. -/
theorem mask_correlated_label_obstruction {N : ℕ} [NeZero N]
    (x t u : ZMod N) (htu : t ≠ u) (weight : ZMod N → ℂ)
    (ht : weight t ≠ 0) (hu : weight u ≠ 0) :
    ¬ ∃ (ψ : ZMod N → ℂ) (z : ZMod N), ∀ r v,
      weight r * maskedCharacter 1 (x+r) v = ψ r * maskedCharacter 1 z v := by
  rintro ⟨ψ,z,h⟩
  have label (r : ZMod N) (hr : weight r ≠ 0) : x+r = z := by
    have amplitude := h r 0
    simp [maskedCharacter] at amplitude
    have test := h r 1
    simp only [maskedCharacter,mul_one,one_mul,← amplitude] at test
    exact ZMod.injective_stdAddChar (mul_left_cancel₀ hr test)
  exact htu (add_left_cancel ((label t ht).trans (label u hu).symm))

/-- Both sides of the physical estimator use distinct copies of the
classical odd mask. They share the original preparation by this
placement, with all other estimator wires outside the image. -/
def maskOddPorts (n s : ℕ) (A R R₁ S₁ R₂ S₂ F U D : Type) :
    Words n ↪ (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D) where
  toFun
    | .inl i => .inl (.inl (.inl (.inr (.inl (.inl (.inl i))))))
    | .inr i => .inl (.inl (.inl (.inr (.inr (.inl (.inl i))))))
  inj' := by rintro (i|i) (j|j) h <;> cases h <;> rfl


def maskOutputPorts (n s : ℕ) (A R R₁ S₁ R₂ S₂ F U D : Type) :
    Words n ↪ (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D) where
  toFun
    | .inl i => .inl (.inl (.inl (.inl (.inl (.inr (.inl i))))))
    | .inr i => .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inl i)))))))
  inj' := by rintro (i|i) (j|j) h <;> cases h <;> rfl

/-- The additive-mask word tested by the final Hadamards. -/
def maskAdditiveWordPorts (n s : ℕ) (A R R₁ S₁ R₂ S₂ F U D : Type) :
    Fin n ↪ (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D) :=
  ⟨fun i => .inl (.inl (.inr i)), by intro i j h; cases h; rfl⟩

/-- The placed odd-mask preparation multiplies a fixed spectator slice
by the exact correlated mask amplitude. The scalar is the amplitude
supplied by the additive stage on that slice. -/
theorem mask_routed_odd_prefix {k s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype F] [Fintype U] [Fintype D]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U] [DecidableEq D]
    (odd : Program (Words (k+1)))
    (h : run odd (NativeBank.basis (fun _ => false)) = fun x =>
      if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet k (x ∘ Sum.inl) else 0)
    (φ : Ket (MaskRoutedWire (k+1) s A R R₁ S₁ R₂ S₂ F U ⊕ D)) (y : _ → Bool) (c : ℂ) :
    let a := maskOddPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D
    (fun b => φ (Manuscript.Pair.glue a b y)) =
      c • NativeBank.basis (fun _ => false) →
    run (Manuscript.Pair.placeProg a odd) φ y =
      c * (if (y ∘ a) ∘ Sum.inl = (y ∘ a) ∘ Sum.inr
        then oddMaskKet k ((y ∘ a) ∘ Sum.inl) else 0) := by
  dsimp only
  intro boundary
  rw [Manuscript.Pair.placeProg_apply,boundary,← linearRun_apply,map_smul,Pi.smul_apply,
    linearRun_apply,h,smul_eq_mul]

/-- The additive branch indexed by `t` has the unique quotient
input word `x+t` and the exact uniform amplitude. -/
theorem mask_additive_basis_coefficient (n : ℕ) (x t z : Fin n → Bool) :
    maskedAdditiveInput n (NativeBank.basis x) (Sum.elim t z) =
      if wordValue z = wordValue x + wordValue t then Slots.scale^n else 0 := by
  have eq : wordEquiv n (wordValue z - wordValue t) = x ↔
      wordValue z = wordValue x + wordValue t := by
    change wordEquiv n (wordValue z - wordValue t) = x ↔ _
    rw [Equiv.apply_eq_iff_eq_symm_apply]
    exact sub_eq_iff_eq_add
  change Slots.scale^n * NativeBank.basis x (wordEquiv n (wordValue z - wordValue t)) = _
  simp [NativeBank.basis,eq,mul_ite]

/-- The mask preparation on the common physical layout. The spectator
amplitude includes the supplied gradient, and the two odd words are
initialized to zero. -/
theorem mask_routed_prefix_coefficient {k s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype F] [Fintype U] [Fintype D]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U] [DecidableEq D]
    (add : Program (MaskRoutedWire (k+1) s A R R₁ S₁ R₂ S₂ F U ⊕ D))
    (p : Program (Words (k+1) ⊕ D))
    (hp : add = Manuscript.Pair.placeProg (maskAdditivePorts (k+1) s A R R₁ S₁ R₂ S₂ F U D) p)
    (odd : Program (Words (k+1)))
    (ho : run odd (NativeBank.basis (fun _ => false)) = fun x =>
      if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet k (x ∘ Sum.inl) else 0)
    (ψ : Ket (Fin (k+1))) (φ : Ket (MaskRoutedWire (k+1) s A R R₁ S₁ R₂ S₂ F U ⊕ D))
    (y : _ → Bool) (c : ℂ) :
    let a := maskOddPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D
    let t := maskAdditivePorts (k+1) s A R R₁ S₁ R₂ S₂ F U D
    let src := cleanInput (A := D) (tensor (NativeBank.basis (fun _ : Fin (k+1) => false)) ψ)
    let dst := cleanInput (A := D) (maskedAdditiveInput (k+1) ψ)
    run p src = dst →
    (∀ b v, φ (Manuscript.Pair.glue t v (Manuscript.Pair.glue a b y)) =
      (c * NativeBank.basis (fun _ => false) b) * src v) →
    run (add ++ Manuscript.Pair.placeProg a odd) φ y =
      (c * dst (y ∘ t)) *
        (if (y ∘ a) ∘ Sum.inl = (y ∘ a) ∘ Sum.inr
          then oddMaskKet k ((y ∘ a) ∘ Sum.inl) else 0) := by
  dsimp only
  intro act h
  rw [run_append]
  apply mask_routed_odd_prefix odd ho
  funext b
  rw [hp,Manuscript.Pair.placeProg_apply]
  have slice : (fun v => φ (Manuscript.Pair.glue
      (maskAdditivePorts (k+1) s A R R₁ S₁ R₂ S₂ F U D) v
      (Manuscript.Pair.glue (maskOddPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D) b y))) = (c * NativeBank.basis (fun _ => false) b) •
        cleanInput (A := D) (tensor (NativeBank.basis (fun _ : Fin (k+1) => false)) ψ) := by
    funext v
    exact h b v
  rw [slice,← linearRun_apply,map_smul,Pi.smul_apply,linearRun_apply,act,smul_eq_mul]
  have outside : (Manuscript.Pair.glue (maskOddPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D) b y) ∘
      maskAdditivePorts (k+1) s A R R₁ S₁ R₂ S₂ F U D =
        y ∘ maskAdditivePorts (k+1) s A R R₁ S₁ R₂ S₂ F U D := by
    funext j
    apply Manuscript.Pair.glue_out
    rintro ⟨i,hi⟩
    rcases i with i|i <;> rcases j with (j|j)|j <;> cases hi
  rw [outside]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

section PreparedPrefix

variable {n s : ℕ} {A R R₁ S₁ R₂ S₂ P Q U D : Type}
variable [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
variable [Fintype P] [Fintype Q] [Fintype U] [Fintype D]
variable [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
variable [DecidableEq R₂] [DecidableEq S₂] [DecidableEq P] [DecidableEq Q]
variable [DecidableEq U] [DecidableEq D]

local notation "F" => MaskPhasePrivate n P Q
local notation "W" => MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U
local notation "aPorts" => maskOddPorts n s A R R₁ S₁ R₂ S₂ F U D
local notation "tPorts" => maskAdditivePorts n s A R R₁ S₁ R₂ S₂ F U D
local notation "pPorts" => maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U
local notation "chart" => maskFourierRoute n P Q U

/-- All the local Fourier-preparation wires except its quotient word. -/
def maskPrepareRestPort : ((Fin n ⊕ Fin n) ⊕ (P ⊕ (Fin n ⊕ Q))) → MaskPhaseWire n P Q
  | .inl (.inl i) => .inl (.inl (.inr i))
  | .inl (.inr i) => .inl (.inr i)
  | .inr i => .inr i

def maskPrepareRestKet : Ket ((Fin n ⊕ Fin n) ⊕ (P ⊕ (Fin n ⊕ Q))) :=
  tensor (NativeBank.basis (fun _ => false))
    (tensor (NativeBank.basis (fun _ : P => false)) (cleanInput (A := Q) (gradient n)))

private theorem mask_prepare_input_factor (ψ : Ket (Fin n)) (x : MaskPhaseWire n P Q → Bool) :
    tensor (cleanInput (A := Fin n) (tensor ψ (NativeBank.basis (fun _ : Fin n => false))))
      (tensor (NativeBank.basis (fun _ : P => false)) (cleanInput (A := Q) (gradient n))) x =
      ψ (fun i => x (.inl (.inl (.inl i)))) * maskPrepareRestKet (x ∘ maskPrepareRestPort) := by
  simp only [tensor,cleanInput,maskPrepareRestKet,NativeBank.basis]
  have zero : ((x ∘ maskPrepareRestPort) ∘ Sum.inl = (fun _ => false)) ↔
      (∀ i, x (.inl (.inr i)) = false) ∧ (fun i => x (.inl (.inl (.inr i)))) = (fun _ => false) := by
    constructor
    · intro h
      exact ⟨fun i => congrFun h (.inr i),funext fun i => congrFun h (.inl i)⟩
    · rintro ⟨h₁,h₂⟩
      funext i
      rcases i with i|i
      · exact congrFun h₂ i
      · exact h₁ i
  rw [zero]
  simp only [Function.comp_def,maskPrepareRestPort]
  by_cases hV : (fun i : Fin n => x (.inl (.inl (.inr i)))) = (fun _ => false) <;>
    by_cases hF : ∀ i : Fin n, x (.inl (.inr i)) = false <;>
    by_cases hP : (fun i : P => x (.inr (.inl i))) = (fun _ => false) <;>
    by_cases hQ : ∀ i : Q, x (.inr (.inr (.inr i))) = false <;>
    simp [hV,hF,hP,hQ]

/-- The state before additive and odd preparation. The factor `σ`
tests wires outside all three preparations, so it may impose the
outer blank-work tests without constraining a mask or character word. -/
def maskPrefixInput
    (σ : Ket (W ⊕ D)) (ψ : Ket (Fin n)) : Ket (W ⊕ D) :=
  fun y => (σ y * maskPrepareRestKet
    (y ∘ Sum.inl ∘ pPorts ∘ chart ∘ Sum.inl ∘ maskPrepareRestPort)) *
    NativeBank.basis (fun _ => false) (y ∘ aPorts) *
    cleanInput (A := D) (tensor (NativeBank.basis (fun _ : Fin n => false)) ψ) (y ∘ tPorts)

/-- Exact coefficient of the additive-plus-odd prefix on the initialized
input. The supplied gradient and all preparation work are carried by
the spectator factor. -/
private theorem mask_prefix_initialized
    (p : Program (Words n ⊕ D)) (odd : Program (Words n))
    (scale : Ket (Fin n)) (ψ : Ket (Fin n)) (σ : Ket (W ⊕ D))
    (hσ : ∀ b v w, σ (Manuscript.Pair.glue tPorts v (Manuscript.Pair.glue aPorts b w)) = σ w)
    (hp : run p (cleanInput (A := D)
      (tensor (NativeBank.basis (fun _ : Fin n => false)) ψ)) =
      cleanInput (A := D) (maskedAdditiveInput n ψ))
    (ho : run odd (NativeBank.basis (fun _ => false)) = fun x =>
      if x ∘ Sum.inl = x ∘ Sum.inr then scale (x ∘ Sum.inl) else 0)
    (y : W ⊕ D → Bool) :
    run (Manuscript.Pair.placeProg tPorts p ++ Manuscript.Pair.placeProg aPorts odd)
        (maskPrefixInput σ ψ) y =
      (σ y * maskPrepareRestKet
        (y ∘ Sum.inl ∘ pPorts ∘ chart ∘ Sum.inl ∘ maskPrepareRestPort)) *
      cleanInput (A := D) (maskedAdditiveInput n ψ) (y ∘ tPorts) *
      (if (y ∘ aPorts) ∘ Sum.inl = (y ∘ aPorts) ∘ Sum.inr
        then scale ((y ∘ aPorts) ∘ Sum.inl) else 0) := by
  let c := σ y * maskPrepareRestKet
    (y ∘ Sum.inl ∘ pPorts ∘ chart ∘ Sum.inl ∘ maskPrepareRestPort)
  have rest (b v) :
      Manuscript.Pair.glue tPorts v (Manuscript.Pair.glue aPorts b y) ∘
        Sum.inl ∘ pPorts ∘ chart ∘ Sum.inl ∘ maskPrepareRestPort =
      y ∘ Sum.inl ∘ pPorts ∘ chart ∘ Sum.inl ∘ maskPrepareRestPort := by
    funext j
    simp only [Function.comp_apply]
    rw [Manuscript.Pair.glue_out, Manuscript.Pair.glue_out]
    all_goals
      rintro ⟨i,hi⟩
      rcases j with (j|j)|(j|(j|j))
      all_goals first
        | rcases i with (i|i)|i <;> cases hi
        | rcases i with i|i <;> cases hi
  have readOdd (b v) :
      Manuscript.Pair.glue tPorts v (Manuscript.Pair.glue aPorts b y) ∘ aPorts = b := by
    funext j
    rw [Function.comp_apply, Manuscript.Pair.glue_out, Manuscript.Pair.glue_e]
    rintro ⟨i,hi⟩
    rcases i with (i|i)|i <;> rcases j with j|j <;> cases hi
  have readAdd (b v) :
      Manuscript.Pair.glue tPorts v (Manuscript.Pair.glue aPorts b y) ∘ tPorts = v :=
    funext fun j => Manuscript.Pair.glue_e _ _ _ j
  have idle (b) : Manuscript.Pair.glue aPorts b y ∘ tPorts = y ∘ tPorts := by
    funext j
    apply Manuscript.Pair.glue_out
    rintro ⟨i,hi⟩
    rcases i with i|i <;> rcases j with (j|j)|j <;> cases hi
  rw [run_append,Manuscript.Pair.placeProg_apply]
  have added : (fun b => run (Manuscript.Pair.placeProg tPorts p) (maskPrefixInput σ ψ)
      (Manuscript.Pair.glue aPorts b y)) =
      (c * cleanInput (A := D) (maskedAdditiveInput n ψ) (y ∘ tPorts)) •
        NativeBank.basis (fun _ => false) := by
    funext b
    rw [Manuscript.Pair.placeProg_apply,idle]
    have h : (fun v => maskPrefixInput σ ψ
        (Manuscript.Pair.glue tPorts v (Manuscript.Pair.glue aPorts b y))) =
        (c * NativeBank.basis (fun _ => false) b) •
          cleanInput (A := D) (tensor (NativeBank.basis (fun _ : Fin n => false)) ψ) := by
      funext v
      simp only [maskPrefixInput,hσ,rest,readOdd,readAdd,Pi.smul_apply,smul_eq_mul,c]
    rw [h,← linearRun_apply,map_smul,Pi.smul_apply,linearRun_apply,hp,smul_eq_mul]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [added,← linearRun_apply,map_smul,Pi.smul_apply,linearRun_apply,ho,smul_eq_mul]

/-- Zero test on precisely the wires outside the prepared registers. -/
def maskPrefixZeroSpectator : Ket (W ⊕ D) := by
  classical
  exact fun y =>
    if ∀ i, i ∉ Set.range tPorts → i ∉ Set.range aPorts →
      i ∉ Set.range (Sum.inl ∘ pPorts ∘ chart ∘ Sum.inl) → y i = false
    then 1 else 0

private theorem mask_prefix_zero_spectator_masks (b v) (y : W ⊕ D → Bool) :
    maskPrefixZeroSpectator (Manuscript.Pair.glue tPorts v (Manuscript.Pair.glue aPorts b y)) =
      maskPrefixZeroSpectator y := by
  unfold maskPrefixZeroSpectator
  congr 1
  apply propext
  constructor <;> intro h j hjt hja hjp
  · have eq := h j hjt hja hjp
    rwa [Manuscript.Pair.glue_out _ _ _ _ hjt,Manuscript.Pair.glue_out _ _ _ _ hja] at eq
  · rw [Manuscript.Pair.glue_out _ _ _ _ hjt,Manuscript.Pair.glue_out _ _ _ _ hja]
    exact h j hjt hja hjp

private theorem mask_prefix_zero_spectator_prepare (y : W → Bool) (d : D → Bool)
    (q : MaskPhaseWire n P Q → Bool) :
    maskPrefixZeroSpectator (Sum.elim (Manuscript.Pair.glue pPorts
      (Sum.elim q (y ∘ pPorts ∘ chart ∘ Sum.inr) ∘ (chart).symm) y) d) =
      maskPrefixZeroSpectator (Sum.elim y d) := by
  classical
  have eq (j : W ⊕ D) (hj : j ∉ Set.range (Sum.inl ∘ pPorts ∘ chart ∘ Sum.inl)) :
      Sum.elim (Manuscript.Pair.glue pPorts
        (Sum.elim q (y ∘ pPorts ∘ chart ∘ Sum.inr) ∘ (chart).symm) y) d j = Sum.elim y d j := by
    rcases j with j|j
    · change Manuscript.Pair.glue pPorts
        (Sum.elim q (y ∘ pPorts ∘ chart ∘ Sum.inr) ∘ (chart).symm) y j = y j
      by_cases inside : j ∈ Set.range pPorts
      · obtain ⟨v,rfl⟩ := inside
        obtain ⟨i,rfl⟩ := (chart).surjective v
        rcases i with i|i
        · exact (hj ⟨i,rfl⟩).elim
        · rw [Manuscript.Pair.glue_e]
          simp [Function.comp_def]
      · exact Manuscript.Pair.glue_out _ _ _ _ inside
    · rfl
  unfold maskPrefixZeroSpectator
  congr 1
  apply propext
  constructor <;> intro h j hjt hja hjp
  · have act := h j hjt hja hjp
    rwa [eq j hjp] at act
  · rw [eq j hjp]
    exact h j hjt hja hjp

/-- The placed Fourier preparation acts on the actual additive and odd
prefix. At the additive test word (t), its quotient input is (x+t). -/
theorem mask_prepared_prefix_coefficient
    (p : Program (Words n ⊕ D)) (odd : Program (Words n))
    (prepare : Program (MaskFourierSpine n ⊕ (F ⊕ U)))
    (μ : Ket (Fin n)) (x : Fin n → Bool) (σ : Ket (W ⊕ D))
    (hσ : ∀ b v w, σ (Manuscript.Pair.glue tPorts v (Manuscript.Pair.glue aPorts b w)) = σ w)
    (hσ' : ∀ (y : W → Bool) (d : D → Bool) (q : MaskPhaseWire n P Q → Bool),
      σ (Sum.elim (Manuscript.Pair.glue pPorts
        (Sum.elim q (y ∘ pPorts ∘ chart ∘ Sum.inr) ∘ (chart).symm) y) d) =
      σ (Sum.elim y d))
    (hp : ∀ ψ, run p (cleanInput (A := D)
      (tensor (NativeBank.basis (fun _ : Fin n => false)) ψ)) =
      cleanInput (A := D) (maskedAdditiveInput n ψ))
    (ho : run odd (NativeBank.basis (fun _ => false)) = fun x =>
      if x ∘ Sum.inl = x ∘ Sum.inr then μ (x ∘ Sum.inl) else 0)
    (hprepare : ∀ (φ : Ket (MaskPhaseWire n P Q ⊕ (Fin n ⊕ U))) (b : _ → Bool)
        (ψ : Ket (Fin n)),
      let resources := tensor (NativeBank.basis (fun _ : P => false))
        (cleanInput (A := Q) (gradient n))
      let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
      Spectator.slice φ b = embed (tensor ψ (NativeBank.basis (fun _ : Fin n => false))) →
      Spectator.slice (relabel (chart).symm (run prepare (relabel chart φ))) b =
        embed (maskFourierLift n ψ))
    (y : W → Bool) (d : D → Bool) :
    let t := fun i : Fin n => y (.inl (.inr i))
    let z := wordEquiv n (wordValue x + wordValue t)
    let w := y ∘ pPorts ∘ chart ∘ Sum.inl
    let a := Sum.elim y d ∘ aPorts
    let c := (if ∀ i, d i = false then σ (Sum.elim y d) * Slots.scale^n else 0) *
      (if a ∘ Sum.inl = a ∘ Sum.inr then μ (a ∘ Sum.inl) else 0)
    let φ := run (Manuscript.Pair.placeProg tPorts p ++ Manuscript.Pair.placeProg aPorts odd)
      (maskPrefixInput σ (NativeBank.basis x))
    run (Manuscript.Pair.placeProg pPorts prepare) (Spectator.slice φ d) y =
      c * tensor (cleanInput (A := Fin n) (tensor (NativeBank.basis z)
        (wordCharacter n (Slots.scale^n) (wordResidue (wordValue z)))))
        (tensor (NativeBank.basis (fun _ : P => false))
          (cleanInput (A := Q) (gradient n))) w := by
  dsimp only
  apply mask_with_fourier_prepare_basis_prefix
  · intro inp
    exact hprepare _ _ _ inp
  intro q
  let b := Manuscript.Pair.glue pPorts
    (Sum.elim q (y ∘ pPorts ∘ chart ∘ Sum.inr) ∘ (chart).symm) y
  let t := fun i : Fin n => y (.inl (.inr i))
  let z := wordEquiv n (wordValue x + wordValue t)
  let a := Sum.elim y d ∘ aPorts
  change run (Manuscript.Pair.placeProg tPorts p ++ Manuscript.Pair.placeProg aPorts odd)
    (maskPrefixInput σ (NativeBank.basis x)) (Sum.elim b d) = _
  rw [mask_prefix_initialized p odd μ _ σ hσ (hp _) ho,hσ']
  obtain ⟨hbcore,hbg,hbv,hbt,_,_⟩ :=
    mask_prepare_core_coordinates n s A R R₁ S₁ R₂ S₂ P Q U y q
  change ∀ i, b (.inl (.inr i)) = t i at hbt
  have rest : Sum.elim b d ∘ Sum.inl ∘ pPorts ∘ chart ∘ Sum.inl ∘ maskPrepareRestPort =
      q ∘ maskPrepareRestPort := by
    funext j
    simp only [Function.comp_apply,Sum.elim_inl,b,Manuscript.Pair.glue_e,Equiv.symm_apply_apply]
  have addWord : Sum.elim b d ∘ tPorts =
      Sum.elim (Sum.elim t (fun i => q (.inl (.inl (.inl i))))) d := by
    funext j
    rcases j with (i|i)|i
    · exact hbt i
    · exact hbcore (.inl (.inr (.inl i)))
    · rfl
  have oddWord : Sum.elim b d ∘ aPorts = a := by
    funext j
    rcases j with i|i
    · exact hbg (.inl (.inl i))
    · exact hbv (.inl (.inl i))
  rw [rest,addWord,oddWord]
  dsimp only
  rw [mask_prepare_input_factor]
  have add : maskedAdditiveInput n (NativeBank.basis x)
      (Sum.elim t (fun i => q (.inl (.inl (.inl i))))) =
      Slots.scale^n * NativeBank.basis z (fun i => q (.inl (.inl (.inl i)))) := by
    rw [mask_additive_basis_coefficient]
    have eq (v : Fin n → Bool) : wordValue v = wordValue x + wordValue t ↔ v = z := by
      exact (wordEquiv n).symm.eq_symm_apply.symm
    by_cases h : (fun i => q (.inl (.inl (.inl i)))) = z
    · rw [if_pos ((eq _).2 h)]
      simp [NativeBank.basis,h]
    · rw [if_neg (fun e => h ((eq _).1 e))]
      simp [NativeBank.basis,h]
  have clean : cleanInput (A := D) (maskedAdditiveInput n (NativeBank.basis x))
      (Sum.elim (Sum.elim t (fun i => q (.inl (.inl (.inl i))))) d) =
      if ∀ i, d i = false then
        Slots.scale^n * NativeBank.basis z (fun i => q (.inl (.inl (.inl i)))) else 0 := by
    unfold cleanInput
    split
    · rename_i h
      have hd : ∀ i, d i = false := h
      rw [if_pos hd]
      exact add
    · rename_i h
      have hd : ¬ ∀ i, d i = false := h
      rw [if_neg hd]
  rw [clean]
  change _ = ((_ * (if a ∘ Sum.inl = a ∘ Sum.inr then μ (a ∘ Sum.inl) else 0)) *
    (NativeBank.basis z (fun i => q (.inl (.inl (.inl i)))) * maskPrepareRestKet (q ∘ maskPrepareRestPort)))
  by_cases hd : ∀ i, d i = false <;>
    simp only [hd,implies_true,if_true,if_false] <;> ring

/-- The actual prepared prefix with every untouched register initialized
to zero. Failed work tests have zero amplitude in this formula. -/
theorem mask_prepared_clean_prefix_coefficient
    (p : Program (Words n ⊕ D)) (odd : Program (Words n))
    (prepare : Program (MaskFourierSpine n ⊕ (F ⊕ U)))
    (μ : Ket (Fin n)) (x : Fin n → Bool)
    (hp : ∀ ψ, run p (cleanInput (A := D)
      (tensor (NativeBank.basis (fun _ : Fin n => false)) ψ)) =
      cleanInput (A := D) (maskedAdditiveInput n ψ))
    (ho : run odd (NativeBank.basis (fun _ => false)) = fun x =>
      if x ∘ Sum.inl = x ∘ Sum.inr then μ (x ∘ Sum.inl) else 0)
    (hprepare : ∀ (φ : Ket (MaskPhaseWire n P Q ⊕ (Fin n ⊕ U))) (b : _ → Bool)
        (ψ : Ket (Fin n)),
      let resources := tensor (NativeBank.basis (fun _ : P => false))
        (cleanInput (A := Q) (gradient n))
      let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
      Spectator.slice φ b = embed (tensor ψ (NativeBank.basis (fun _ : Fin n => false))) →
      Spectator.slice (relabel (chart).symm (run prepare (relabel chart φ))) b =
        embed (maskFourierLift n ψ))
    (y : W → Bool) (d : D → Bool) :
    let t := fun i : Fin n => y (.inl (.inr i))
    let z := wordEquiv n (wordValue x + wordValue t)
    let w := y ∘ pPorts ∘ chart ∘ Sum.inl
    let a := Sum.elim y d ∘ aPorts
    let c := (if ∀ i, d i = false then maskPrefixZeroSpectator (Sum.elim y d) * Slots.scale^n else 0) *
      (if a ∘ Sum.inl = a ∘ Sum.inr then μ (a ∘ Sum.inl) else 0)
    let φ := run (Manuscript.Pair.placeProg tPorts p ++ Manuscript.Pair.placeProg aPorts odd)
      (maskPrefixInput maskPrefixZeroSpectator (NativeBank.basis x))
    run (Manuscript.Pair.placeProg pPorts prepare) (Spectator.slice φ d) y =
      c * tensor (cleanInput (A := Fin n) (tensor (NativeBank.basis z)
        (wordCharacter n (Slots.scale^n) (wordResidue (wordValue z)))))
        (tensor (NativeBank.basis (fun _ : P => false))
          (cleanInput (A := Q) (gradient n))) w := by
  exact mask_prepared_prefix_coefficient p odd prepare μ x maskPrefixZeroSpectator
    mask_prefix_zero_spectator_masks mask_prefix_zero_spectator_prepare hp ho hprepare y d

/-- The physical spectator zero test consists exactly of the unopened
estimator work, both sample work banks, and the unmasking private work. -/
private theorem mask_prefix_zero_spectator_core
    (v : MaskWiredCore n s A R R₁ S₁ R₂ S₂ → Bool)
    (t : Fin n → Bool) (f : F → Bool) (u : U → Bool) (d : D → Bool) :
    let mid := v ∘ Sum.inl
    let l := v ∘ Sum.inr ∘ Sum.inl
    let r := v ∘ Sum.inr ∘ Sum.inr
    let good :=
      (∀ i, mid (.inl (.inl i)) = false) ∧ mid (.inl (.inr (.inr ()))) = false ∧
      (∀ i, mid (.inr i) = false) ∧
      (∀ i, l (.inl (.inr i)) = false) ∧ (∀ i, l (.inr (.inl i)) = false) ∧
      (∀ i, l (.inr (.inr (.inr i))) = false) ∧
      (∀ i, r (.inl (.inr i)) = false) ∧ (∀ i, r (.inr (.inl i)) = false) ∧
      (∀ i, r (.inr (.inr (.inr i))) = false) ∧ (∀ i, u i = false)
    maskPrefixZeroSpectator (Sum.elim (Sum.elim (Sum.elim v t) (Sum.elim f u)) d) =
      if good then 1 else 0 := by
  dsimp only [maskPrefixZeroSpectator]
  congr 1
  apply propext
  constructor
  · intro test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i
      exact test (.inl (.inl (.inl (.inl (.inl (.inl i)))))) (by
        rintro ⟨((j|j)|j),hj⟩ <;> cases hj) (by rintro ⟨(j|j),hj⟩ <;> cases hj) (by
        rintro ⟨(((j|j)|j)|(j|(j|j))),hj⟩ <;> cases hj)
    · exact test (.inl (.inl (.inl (.inl (.inl (.inr (.inr ()))))))) (by
        rintro ⟨((j|j)|j),hj⟩ <;> cases hj) (by rintro ⟨(j|j),hj⟩ <;> cases hj) (by
        rintro ⟨(((j|j)|j)|(j|(j|j))),hj⟩ <;> cases hj)
    · intro i
      exact test (.inl (.inl (.inl (.inl (.inr i))))) (by
        rintro ⟨((j|j)|j),hj⟩ <;> cases hj) (by rintro ⟨(j|j),hj⟩ <;> cases hj) (by
        rintro ⟨(((j|j)|j)|(j|(j|j))),hj⟩ <;> cases hj)
    · intro i
      exact test (.inl (.inl (.inl (.inr (.inl (.inl (.inr i))))))) (by
        rintro ⟨((j|j)|j),hj⟩ <;> cases hj) (by rintro ⟨(j|j),hj⟩ <;> cases hj) (by
        rintro ⟨(((j|j)|j)|(j|(j|j))),hj⟩ <;> cases hj)
    · intro i
      exact test (.inl (.inl (.inl (.inr (.inl (.inr (.inl i))))))) (by
        rintro ⟨((j|j)|j),hj⟩ <;> cases hj) (by rintro ⟨(j|j),hj⟩ <;> cases hj) (by
        rintro ⟨(((j|j)|j)|(j|(j|j))),hj⟩ <;> cases hj)
    · intro i
      exact test (.inl (.inl (.inl (.inr (.inl (.inr (.inr (.inr i)))))))) (by
        rintro ⟨((j|j)|j),hj⟩ <;> cases hj) (by rintro ⟨(j|j),hj⟩ <;> cases hj) (by
        rintro ⟨(((j|j)|j)|(j|(j|j))),hj⟩ <;> cases hj)
    · intro i
      exact test (.inl (.inl (.inl (.inr (.inr (.inl (.inr i))))))) (by
        rintro ⟨((j|j)|j),hj⟩ <;> cases hj) (by rintro ⟨(j|j),hj⟩ <;> cases hj) (by
        rintro ⟨(((j|j)|j)|(j|(j|j))),hj⟩ <;> cases hj)
    · intro i
      exact test (.inl (.inl (.inl (.inr (.inr (.inr (.inl i))))))) (by
        rintro ⟨((j|j)|j),hj⟩ <;> cases hj) (by rintro ⟨(j|j),hj⟩ <;> cases hj) (by
        rintro ⟨(((j|j)|j)|(j|(j|j))),hj⟩ <;> cases hj)
    · intro i
      exact test (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr i)))))))) (by
        rintro ⟨((j|j)|j),hj⟩ <;> cases hj) (by rintro ⟨(j|j),hj⟩ <;> cases hj) (by
        rintro ⟨(((j|j)|j)|(j|(j|j))),hj⟩ <;> cases hj)
    · intro i
      exact test (.inl (.inr (.inr i))) (by
        rintro ⟨((j|j)|j),hj⟩ <;> cases hj) (by rintro ⟨(j|j),hj⟩ <;> cases hj) (by
        rintro ⟨(((j|j)|j)|(j|(j|j))),hj⟩ <;> cases hj)
  · rintro ⟨hPair,hEven,hR,hLFin,hLR,hLS,hRFin,hRR,hRS,hU⟩ i ht ha hp
    rcases i with (((((i|(i|i))|i)|((i|i)|(i|(i|i)))|((i|i)|(i|(i|i))))|i)|((i|(i|i))|i))|i
    · exact hPair i
    · exact (ht ⟨.inl (.inr i),rfl⟩).elim
    · cases i
      exact hEven
    · exact hR i
    · exact (ha ⟨.inl i,rfl⟩).elim
    · exact hLFin i
    · exact hLR i
    · exact (hp ⟨.inr (.inr (.inl i)),rfl⟩).elim
    · exact hLS i
    · exact (ha ⟨.inr i,rfl⟩).elim
    · exact hRFin i
    · exact hRR i
    · exact (hp ⟨.inl (.inl (.inr i)),rfl⟩).elim
    · exact hRS i
    · exact (ht ⟨.inl (.inl i),rfl⟩).elim
    · exact (hp ⟨.inl (.inr i),rfl⟩).elim
    · exact (hp ⟨.inr (.inl i),rfl⟩).elim
    · exact (hp ⟨.inr (.inr (.inr i)),rfl⟩).elim
    · exact hU i
    · exact (ht ⟨.inr i,rfl⟩).elim

private noncomputable def maskTest (p : Prop) : ℂ := by
  classical
  exact if p then 1 else 0

private theorem maskTest_mul (p : Prop) (i : Decidable p) (x : ℂ) :
    @ite ℂ p i x 0 = maskTest p * x := by
  by_cases h : p <;> simp [maskTest,h]

private theorem maskTest_and (p q : Prop) :
    maskTest (p ∧ q) = maskTest p * maskTest q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [maskTest,hp,hq]

/-- The placed prefix has exactly the unit-indexed input of the native
sandwich at a fixed additive test word and private work word. -/
theorem mask_prepared_prefix_core_sum
    (k s : ℕ) {A R R₁ S₁ R₂ S₂ P Q U D : Type}
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype P] [Fintype Q] [Fintype U] [Fintype D]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq P] [DecidableEq Q]
    [DecidableEq U] [DecidableEq D]
    (p : Program (Words (k+2) ⊕ D)) (odd : Program (Words (k+2)))
    (prepare : Program (MaskFourierSpine (k+2) ⊕ (MaskPhasePrivate (k+2) P Q ⊕ U)))
    (x t : Fin (k+2) → Bool) (f : MaskPhasePrivate (k+2) P Q → Bool)
    (u : U → Bool) (d : D → Bool)
    (hp : ∀ ψ, run p (cleanInput (A := D)
      (tensor (NativeBank.basis (fun _ : Fin (k+2) => false)) ψ)) =
      cleanInput (A := D) (maskedAdditiveInput (k+2) ψ))
    (ho : run odd (NativeBank.basis (fun _ => false)) = fun x =>
      if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet (k+1) (x ∘ Sum.inl) else 0)
    (hprepare :
      ∀ (φ : Ket (MaskPhaseWire (k+2) P Q ⊕ (Fin (k+2) ⊕ U))) (b : _ → Bool)
        (ψ : Ket (Fin (k+2))),
      let e := maskFourierRoute (k+2) P Q U
      let resources := tensor (NativeBank.basis (fun _ : P => false))
        (cleanInput (A := Q) (gradient (k+2)))
      let embed (χ : Ket (Words (k+2))) := tensor (cleanInput (A := Fin (k+2)) χ) resources
      Spectator.slice φ b = embed (tensor ψ (NativeBank.basis (fun _ : Fin (k+2) => false))) →
      Spectator.slice (relabel e.symm (run prepare (relabel e φ))) b =
        embed (maskFourierLift (k+2) ψ)) :
    let n := k+2
    let PrepWork := MaskPhasePrivate n P Q
    let ports := maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ PrepWork U
    let a := maskOddPorts n s A R R₁ S₁ R₂ S₂ PrepWork U D
    let add := maskAdditivePorts n s A R R₁ S₁ R₂ S₂ PrepWork U D
    let φ := run (Manuscript.Pair.placeProg add p ++ Manuscript.Pair.placeProg a odd)
      (maskPrefixInput (A := A) (R := R) (R₁ := R₁) (S₁ := S₁) (R₂ := R₂) (S₂ := S₂)
        (P := P) (Q := Q) (U := U) maskPrefixZeroSpectator (NativeBank.basis x))
    let ψpre := run (Manuscript.Pair.placeProg ports prepare) (Spectator.slice φ d)
    let z := wordEquiv n (wordValue x + wordValue t)
    let zero := NativeBank.basis (fun _ : Transcript n s => false)
    let raw := maskEstimatorBoundary n s A R zero zero (Sum.elim z (fun _ : Unit => false))
    let core : Ket (MaskWiredCore n s A R R₁ S₁ R₂ S₂) :=
      ∑ a : (ZMod (4*2^k))ˣ, Slots.scale^(k+1) •
        tensor raw (tensor
          (maskSampleSupportKet n R₁ S₁ (Slots.scale^n) (-1) (maskUnitWordEquiv k a).val)
          (maskSampleSupportKet n R₂ S₂ (Slots.scale^n) (wordResidue (wordValue z))
            (maskUnitWordEquiv k a).val))
    Spectator.slice (Spectator.slice ψpre (Sum.elim f u)) t =
      (if (∀ i, f i = false) ∧ (∀ i, u i = false) ∧ (∀ i, d i = false)
        then Slots.scale^n else 0) • core := by
  dsimp only
  funext v
  let y := Sum.elim (Sum.elim v t) (Sum.elim f u)
  have lhs := mask_prepared_clean_prefix_coefficient (s := s)
    p odd prepare (oddMaskKet (k+1)) x hp ho hprepare y d
  change _ = _ at lhs
  rw [Spectator.slice,Spectator.slice, lhs]
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  rw [mask_prepared_core_sum]
  dsimp only [y]
  rw [mask_prefix_zero_spectator_core]
  let n := k+2
  let z := wordEquiv n (wordValue x + wordValue t)
  let m := v ∘ Sum.inl
  let l := v ∘ Sum.inr ∘ Sum.inl
  let r := v ∘ Sum.inr ∘ Sum.inr
  have raw :
      maskEstimatorBoundary n s A R (NativeBank.basis (fun _ => false))
        (NativeBank.basis (fun _ => false)) (Sum.elim z (fun _ => false)) m =
      if (∀ i, m (.inl (.inl i)) = false) ∧ m (.inl (.inr (.inr ()))) = false ∧
          (∀ i, m (.inr i) = false) then
        NativeBank.basis z (fun i => m (.inl (.inr (.inl i)))) else 0 := by
    classical
    rw [maskEstimatorBoundary_blank]
    have eq : m = Sum.elim (Sum.elim (fun _ => false) (Sum.elim z (fun _ => false))) (fun _ => false) ↔
        (∀ i, m (.inl (.inl i)) = false) ∧ m (.inl (.inr (.inr ()))) = false ∧
          (∀ i, m (.inr i) = false) ∧ (fun i => m (.inl (.inr (.inl i)))) = z := by
      constructor
      · intro h
        exact ⟨fun i => congrFun h _, congrFun h _, fun i => congrFun h _,
          funext fun i => congrFun h _⟩
      · rintro ⟨h₁,h₂,h₃,h₄⟩
        funext i
        rcases i with ((i|(i|i))|i)
        · exact h₁ i
        · exact congrFun h₄ i
        · cases i
          exact h₂
        · exact h₃ i
    simp only [NativeBank.basis]
    by_cases h : m = Sum.elim (Sum.elim (fun _ => false) (Sum.elim z (fun _ => false))) (fun _ => false)
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := eq.mp h
      rw [if_pos h,if_pos ⟨h₁,h₂,h₃⟩,if_pos h₄]
    · rw [if_neg h]
      by_cases good : (∀ i, m (.inl (.inl i)) = false) ∧ m (.inl (.inr (.inr ()))) = false ∧
          (∀ i, m (.inr i) = false)
      · rw [if_pos good,if_neg (fun same => h (eq.mpr ⟨good.1,good.2.1,good.2.2,same⟩))]
      · rw [if_neg good]
  have work : (∀ i, f i = false) ↔
      (∀ i, f (.inl i) = false) ∧ (∀ i, f (.inr (.inl i)) = false) ∧
        ∀ i, f (.inr (.inr i)) = false := by
    constructor
    · intro h
      exact ⟨fun _ => h _,fun _ => h _,fun _ => h _⟩
    · rintro ⟨h₁,h₂,h₃⟩ (i|(i|i))
      · exact h₁ i
      · exact h₂ i
      · exact h₃ i
  have grad : gradient n = wordCharacter n (Slots.scale^n) (-1) := by
    rw [PhaseGradientBlock.scale_pow_sqrt]
    exact funext (gradient_character n)
  have gr (v : Fin (k+2) → Bool) :
      gradient (k+2) v = wordCharacter (k+2) (Slots.scale^(k+2)) (-1) v :=
    congrFun grad v
  rw [raw]
  simp only [tensor, cleanInput, NativeBank.basis, work, gr, Function.comp_def,
    maskOddPorts, maskFourierRoute, maskEstimatorSpine, Equiv.coe_fn_mk,
    Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr, l, r, m]
  simp only [funext_iff, maskTest_mul, maskTest_and, mul_one]
  ring

/-- The selected sandwich preserves the retained mask and character
banks in either direction for every estimator ket. -/
def MaskWiredRetainedSector (k s : ℕ) (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
    (middle : Program (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire)) : Prop :=
  ∀ (a z : Fin (k+2) → Bool),
    let η := tensor (maskSampleSupportKet (k+2) R₁.Wire S₁.Wire (Slots.scale^(k+2)) (-1) a)
      (maskSampleSupportKet (k+2) R₂.Wire S₂.Wire (Slots.scale^(k+2))
        (wordResidue (wordValue z)) a)
    ∀ ξ, (∃ ξ', run middle (tensor ξ η) = tensor ξ' η) ∧
      (∃ ξ', run (Inverse.compact middle) (tensor ξ η) = tensor ξ' η)

/-- Clean coefficients of the native sandwich after the physical prefix. -/
def MaskPreparedMiddleCoefficients (k s : ℕ) (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
    (middle : Program (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire)) : Prop :=
  ∀ {P Q U D : Type} [Fintype P] [Fintype Q] [Fintype U] [Fintype D]
    [DecidableEq P] [DecidableEq Q] [DecidableEq U] [DecidableEq D],
  ∀ (p : Program (Words (k+2) ⊕ D)) (odd : Program (Words (k+2)))
  (prepare : Program (MaskFourierSpine (k+2) ⊕ (MaskPhasePrivate (k+2) P Q ⊕ U)))
  (x t : Fin (k+2) → Bool) (f : MaskPhasePrivate (k+2) P Q → Bool)
  (u : U → Bool) (d : D → Bool) (m : (ZMod (4*2^k))ˣ)
  (v : MaskSampleSupport (k+2) R₁.Wire S₁.Wire ⊕ MaskSampleSupport (k+2) R₂.Wire S₂.Wire → Bool)
  (hp : ∀ ψ, run p (cleanInput (A := D)
    (tensor (NativeBank.basis (fun _ : Fin (k+2) => false)) ψ)) =
    cleanInput (A := D) (maskedAdditiveInput (k+2) ψ))
  (ho : run odd (NativeBank.basis (fun _ => false)) = fun x =>
    if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet (k+1) (x ∘ Sum.inl) else 0)
  (hprepare :
    ∀ (φ : Ket (MaskPhaseWire (k+2) P Q ⊕ (Fin (k+2) ⊕ U))) (b : _ → Bool)
      (ψ : Ket (Fin (k+2))),
    let e := maskFourierRoute (k+2) P Q U
    let resources := tensor (NativeBank.basis (fun _ : P => false))
      (cleanInput (A := Q) (gradient (k+2)))
    let embed (χ : Ket (Words (k+2))) := tensor (cleanInput (A := Fin (k+2)) χ) resources
    Spectator.slice φ b = embed (tensor ψ (NativeBank.basis (fun _ : Fin (k+2) => false))) →
    Spectator.slice (relabel e.symm (run prepare (relabel e φ))) b =
      embed (maskFourierLift (k+2) ψ)),
  let n := k+2
  let PrepWork := MaskPhasePrivate n P Q
  let ports := maskEstimatorSpine n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire PrepWork U
  let a := maskOddPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire PrepWork U D
  let add := maskAdditivePorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire PrepWork U D
  let φ := run (Manuscript.Pair.placeProg add p ++ Manuscript.Pair.placeProg a odd)
    (maskPrefixInput (A := A.Wire) (R := R.Wire) (R₁ := R₁.Wire) (S₁ := S₁.Wire) (R₂ := R₂.Wire) (S₂ := S₂.Wire)
      (P := P) (Q := Q) (U := U) maskPrefixZeroSpectator (NativeBank.basis x))
  let ψpre := run (Manuscript.Pair.placeProg ports prepare) (Spectator.slice φ d)
  let z := wordEquiv n (wordValue x + wordValue t)
  let r := wordResidue (wordValue z)
  let a₀ := (maskUnitWordEquiv k m).val
  let η := tensor (maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale^n) (-1) a₀)
    (maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale^n) r a₀)
  let c := if (∀ i, f i = false) ∧ (∀ i, u i = false) ∧ (∀ i, d i = false)
    then Slots.scale^n else 0
  (fun i => v (.inl (.inl (.inl i)))) = a₀ →
  run middle (Spectator.slice (Spectator.slice ψpre (Sum.elim f u)) t)
    (Sum.elim (fun _ => false) v) =
  c * (Slots.scale^(k+1) * ((↑(∑ b : (ZMod (4*2^k))ˣ,
    fourierEstimatorWeight k s m.val b.val *
    fourierEstimatorWeight k s (m.val * maskModulusLayout k r)
      (b.val * maskModulusLayout k r)) : ℂ) * η v))

/-- The selected native sandwich on the actual prepared prefix has the
fixed-mask weight at every clean estimator test. Its coefficient still
contains both character amplitudes, including the supplied catalyst. -/
theorem native_mask_prepared_middle_coefficient_with_sector_width :
    ∃ (B : ℕ) (w : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth w ∧
      ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (middle : Program (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire)),
      depth middle ≤ B ∧
      Fintype.card (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire) ≤ w (k+s) ∧
      MaskWiredRetainedSector k s A R R₁ S₁ R₂ S₂ middle ∧
      MaskPreparedMiddleCoefficients k s A R R₁ S₁ R₂ S₂ middle := by
  obtain ⟨B,w,poly,h⟩ := native_mask_wired_matching_coefficient_width
  refine ⟨B,w,poly,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,middle,depthBound,width,sector,matchCoeff⟩ := h k s
  refine ⟨A,R,R₁,S₁,R₂,S₂,middle,depthBound,width,sector,?_⟩
  intro P Q U D _ _ _ _ _ _ _ _ p odd prepare x t f u d m v hp ho hprepare
  dsimp only
  intro matchWord
  rw [mask_prepared_prefix_core_sum k s p odd prepare x t f u d hp ho hprepare]
  rw [← linearRun_apply,map_smul,Pi.smul_apply,linearRun_apply,smul_eq_mul]
  exact congrArg (_ * ·) (matchCoeff (fun _ => Slots.scale^(k+1))
    (wordEquiv (k+2) (wordValue x + wordValue t)) v m matchWord)

theorem native_mask_prepared_middle_coefficient_with_sector :
    ∃ B : ℕ, ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (middle : Program (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire)),
      depth middle ≤ B ∧
      MaskWiredRetainedSector k s A R R₁ S₁ R₂ S₂ middle ∧
      MaskPreparedMiddleCoefficients k s A R R₁ S₁ R₂ S₂ middle := by
  obtain ⟨B,_,_,h⟩ := native_mask_prepared_middle_coefficient_with_sector_width
  refine ⟨B,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,middle,depthBound,_,sector,act⟩ := h k s
  exact ⟨A,R,R₁,S₁,R₂,S₂,middle,depthBound,sector,act⟩

theorem native_mask_prepared_middle_coefficient :
    ∃ B : ℕ, ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (middle : Program (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire)),
      depth middle ≤ B ∧
      MaskPreparedMiddleCoefficients k s A R R₁ S₁ R₂ S₂ middle := by
  obtain ⟨B,h⟩ := native_mask_prepared_middle_coefficient_with_sector
  refine ⟨B,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,middle,d,_,coeff⟩ := h k s
  exact ⟨A,R,R₁,S₁,R₂,S₂,middle,d,coeff⟩

end PreparedPrefix

/-- The mask and character at a blank sample-support work test. -/
def maskCleanResourceWord {n : ℕ} {R S : Type}
    (a g : Fin n → Bool) : MaskSampleSupport n R S → Bool :=
  Sum.elim (Sum.elim a (fun _ => false)) (Sum.elim (fun _ => false) (Sum.elim g (fun _ => false)))

private theorem mask_clean_resource_word_apply {n : ℕ} {R S : Type}
    [Fintype S] [DecidableEq R] (a g : Fin n → Bool) (scale : ℂ) (z : ZMod (2^n)) :
    maskSampleSupportKet n R S scale z a (maskCleanResourceWord a g) = wordCharacter n scale z g := by
  simp [maskSampleSupportKet,maskCleanResourceWord,tensor,cleanInput,NativeBank.basis,Function.comp_def]

/-- Clean coefficients of the physical prefix, sandwich, and unmasking. -/
def MaskPreparedUnmaskedCoefficients (k s : ℕ) (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
    (middle : Program (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire)) : Prop :=
  ∀ {P Q P' Q' D : Type} [Fintype P] [Fintype Q] [Fintype P'] [Fintype Q'] [Fintype D]
    [DecidableEq P] [DecidableEq Q] [DecidableEq P'] [DecidableEq Q'] [DecidableEq D],
  ∀ (p : Program (Words (k+2) ⊕ D)) (odd : Program (Words (k+2)))
  (prepare unmask : Program (MaskFourierSpine (k+2) ⊕
    (MaskPhasePrivate (k+2) P Q ⊕ MaskPhasePrivate (k+2) P' Q')))
  (x t g v : Fin (k+2) → Bool) (m : (ZMod (4*2^k))ˣ)
  (hp : ∀ ψ, run p (cleanInput (A := D)
    (tensor (NativeBank.basis (fun _ : Fin (k+2) => false)) ψ)) =
    cleanInput (A := D) (maskedAdditiveInput (k+2) ψ))
  (ho : run odd (NativeBank.basis (fun _ => false)) = fun x =>
    if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet (k+1) (x ∘ Sum.inl) else 0)
  (hprepare :
    ∀ (φ : Ket (MaskPhaseWire (k+2) P Q ⊕ (Fin (k+2) ⊕ MaskPhasePrivate (k+2) P' Q'))) (b : _ → Bool)
      (ψ : Ket (Fin (k+2))),
    let e := maskFourierRoute (k+2) P Q (MaskPhasePrivate (k+2) P' Q')
    let resources := tensor (NativeBank.basis (fun _ : P => false))
      (cleanInput (A := Q) (gradient (k+2)))
    let embed (χ : Ket (Words (k+2))) := tensor (cleanInput (A := Fin (k+2)) χ) resources
    Spectator.slice φ b = embed (tensor ψ (NativeBank.basis (fun _ : Fin (k+2) => false))) →
    Spectator.slice (relabel e.symm (run prepare (relabel e φ))) b =
      embed (maskFourierLift (k+2) ψ))
  (hunmask : ∀ (φ : Ket (MaskPhaseWire (k+2) P' Q' ⊕
      (Fin (k+2) ⊕ MaskPhasePrivate (k+2) P Q))) (b : _ → Bool)
      (scale : ℂ) (z : (Fin (k+2) → Bool) → ZMod (2^(k+2))) (ψ : Ket (Fin (k+2))),
    let e := (maskFourierRoute (k+2) P' Q' _).trans (maskFourierSwap (k+2) _ _)
    let resources := tensor (NativeBank.basis (fun _ : P' => false))
      (cleanInput (A := Q') (gradient (k+2)))
    let embed (χ : Ket (Words (k+2))) := tensor (cleanInput (A := Fin (k+2)) χ) resources
    Spectator.slice φ b = embed (fun x => ψ (x ∘ Sum.inl) *
      wordCharacter (k+2) scale (z (x ∘ Sum.inl)) (x ∘ Sum.inr)) →
    Spectator.slice (relabel e.symm (run unmask (relabel e φ))) b =
      embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter (k+2) scale
        (z (x ∘ Sum.inl)-wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr))),
  let n := k+2
  let PrepWork := MaskPhasePrivate n P Q
  let U := MaskPhasePrivate n P' Q'
  let a := maskOddPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire PrepWork U D
  let add := maskAdditivePorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire PrepWork U D
  let φ := run (Manuscript.Pair.placeProg add p ++ Manuscript.Pair.placeProg a odd)
    (maskPrefixInput (A := A.Wire) (R := R.Wire) (R₁ := R₁.Wire) (S₁ := S₁.Wire) (R₂ := R₂.Wire) (S₂ := S₂.Wire)
      (P := P) (Q := Q) (U := U) maskPrefixZeroSpectator (NativeBank.basis x))

  let a₀ := (maskUnitWordEquiv k m).val
  let test := Sum.elim (fun _ => false) (Sum.elim
    (maskCleanResourceWord (R := R₁.Wire) (S := S₁.Wire) a₀ g)
    (maskCleanResourceWord (R := R₂.Wire) (S := S₂.Wire) a₀ v))
  let y := Sum.elim (Sum.elim (Sum.elim test t) (fun _ => false)) (fun _ => false)
  let label (t : Fin n → Bool) := wordResidue (wordValue x + wordValue t)
  let weight (t : Fin n → Bool) : ℂ := ↑(∑ b : (ZMod (4*2^k))ˣ,
    fourierEstimatorWeight k s m.val b.val *
    fourierEstimatorWeight k s (m.val * maskModulusLayout k (label t))
      (b.val * maskModulusLayout k (label t)))
  run (parallel (maskEstimatorWithFourier prepare unmask middle) ([] : Program D)) φ y =
    Slots.scale^n * (Slots.scale^(k+1) * weight t) *
      wordCharacter n (Slots.scale^n) (wordResidue (wordValue x)) v * gradient n g

/-- At a zero-work output test with matching masks, the whole placed
Fourier and estimator part emits the unmasked Fourier character and
the original supplied gradient. -/
theorem native_mask_prepared_unmasked_coefficient_with_sector_width :
    ∃ (B : ℕ) (w : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth w ∧
      ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (middle : Program (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire)),
      depth middle ≤ B ∧
      Fintype.card (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire) ≤ w (k+s) ∧
      MaskWiredRetainedSector k s A R R₁ S₁ R₂ S₂ middle ∧
      MaskPreparedUnmaskedCoefficients k s A R R₁ S₁ R₂ S₂ middle := by
  obtain ⟨B,w,poly,h⟩ := native_mask_prepared_middle_coefficient_with_sector_width
  refine ⟨B,w,poly,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,middle,depthBound,width,sector,act⟩ := h k s
  refine ⟨A,R,R₁,S₁,R₂,S₂,middle,depthBound,width,sector,?_⟩
  intro P Q P' Q' D _ _ _ _ _ _ _ _ _ _ p odd prepare unmask x t g v m hp ho hprepare hunmask
  dsimp only
  let n := k+2
  let label (t : Fin n → Bool) := wordResidue (wordValue x + wordValue t)
  let weight (t : Fin n → Bool) : ℂ := ↑(∑ b : (ZMod (4*2^k))ˣ,
    fourierEstimatorWeight k s m.val b.val *
    fourierEstimatorWeight k s (m.val * maskModulusLayout k (label t))
      (b.val * maskModulusLayout k (label t)))
  let ψ : Ket (Fin n) := fun t => Slots.scale^n * (Slots.scale^(k+1) * weight t)
  let F := MaskPhasePrivate n P Q
  let U := MaskPhasePrivate n P' Q'
  let ports := maskEstimatorSpine n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U
  let add := maskAdditivePorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D
  let oddPorts := maskOddPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D
  let a := (maskUnitWordEquiv k m).val
  let pairWord (γ v : Fin n → Bool) : MaskSampleSupport n R₁.Wire S₁.Wire ⊕
      MaskSampleSupport n R₂.Wire S₂.Wire → Bool :=
    Sum.elim (maskCleanResourceWord a γ) (maskCleanResourceWord a v)
  let coreWord (γ v : Fin n → Bool) : MaskWiredCore n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire → Bool :=
    Sum.elim (fun _ => false) (pairWord γ v)
  let y₀ := Sum.elim (Sum.elim (coreWord g v) t) (fun _ : F ⊕ U => false)
  let y := Sum.elim y₀ (fun _ : D => false)
  let φ := run (Manuscript.Pair.placeProg add p ++ Manuscript.Pair.placeProg oddPorts odd)
    (maskPrefixInput (A := A.Wire) (R := R.Wire) (R₁ := R₁.Wire) (S₁ := S₁.Wire)
      (R₂ := R₂.Wire) (S₂ := S₂.Wire) (P := P) (Q := Q) (U := U)
      maskPrefixZeroSpectator (NativeBank.basis x))
  let e := (maskFourierRoute n P' Q' F).trans (maskFourierSwap n U F)
  have he := mask_with_fourier_unmask_coefficient_labels prepare unmask middle
    φ y ψ (Slots.scale^n) label (fun h => hunmask _ _ _ _ _ h)
  have lab (t : Fin n → Bool) : label t - wordResidue (wordValue t) = wordResidue (wordValue x) := by
    simp [label,wordResidue_add]
  rw [he]
  swap
  ·
    funext q
    let b := Manuscript.Pair.glue ports
      (Sum.elim q (y₀ ∘ ports ∘ e ∘ Sum.inr) ∘ e.symm) y₀
    let qt := fun i => q (.inl (.inl (.inl i)))
    let qg := fun i => q (.inr (.inr (.inl i)))
    let qv := fun i => q (.inl (.inl (.inr i)))
    let qu : U → Bool := fun i =>
      match i with
      | .inl j => q (.inl (.inr j))
      | .inr (.inl j) => q (.inr (.inl j))
      | .inr (.inr j) => q (.inr (.inr (.inr j)))
    obtain ⟨hbcore,hbg,hbv,hbt,hbu,hbf⟩ :=
      mask_unmask_core_resource_coordinates n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire
        P' Q' F y₀ q
    have readWord : b = Sum.elim (Sum.elim (coreWord qg qv) qt) (Sum.elim (fun _ : F => false) qu) := by
      funext i
      rcases i with ((i|(i|i))|i)|(i|i)
      · exact hbcore i
      · refine (hbg i).trans ?_
        rcases i with (i|i)|(i|(i|i)) <;> rfl
      · refine (hbv i).trans ?_
        rcases i with (i|i)|(i|(i|i)) <;> rfl
      · exact hbt i
      · exact hbf i
      · rcases i with i|(i|i) <;> first | exact hbu (.inl i) | exact hbu (.inr (.inl i)) | exact hbu (.inr (.inr i))
    change run middle
      (Spectator.slice (Spectator.slice
        (run (Manuscript.Pair.placeProg ports prepare) (Spectator.slice φ (fun _ => false)))
        (b ∘ Sum.inr)) (b ∘ Sum.inl ∘ Sum.inr)) (b ∘ Sum.inl ∘ Sum.inl) = _
    rw [readWord]
    have hc := act p odd prepare x qt (fun _ : F => false) qu (fun _ : D => false)
      m (pairWord qg qv) hp ho hprepare rfl
    change run middle
      (Spectator.slice (Spectator.slice
        (run (Manuscript.Pair.placeProg ports prepare) (Spectator.slice φ (fun _ => false)))
        (Sum.elim (fun _ : F => false) qu)) qt) (coreWord qg qv) = _
    rw [hc]
    have cleanQ : (∀ i, qu i = false) ↔
        (∀ i : Fin n, q (.inl (.inr i)) = false) ∧
        (fun i : P' => q (.inr (.inl i))) = (fun _ => false) ∧
        ∀ i : Q', q (.inr (.inr (.inr i))) = false := by
      constructor
      · intro h
        exact ⟨fun i => h (.inl i), funext fun i => h (.inr (.inl i)),
          fun i => h (.inr (.inr i))⟩
      · rintro ⟨h₁,h₂,h₃⟩ (i|(i|i))
        · exact h₁ i
        · exact congrFun h₂ i
        · exact h₃ i
    have rr : wordResidue (wordValue (wordEquiv n (wordValue x + wordValue qt))) = label qt := by
      simp [wordValue,label,n]
    have gr : wordCharacter n (Slots.scale^n) (-1) qg = gradient n qg := by
      rw [PhaseGradientBlock.scale_pow_sqrt]
      exact (gradient_character n qg).symm
    have readg := mask_clean_resource_word_apply (R := R₁.Wire) (S := S₁.Wire) a qg (Slots.scale^n) (-1)
    have readv := mask_clean_resource_word_apply (R := R₂.Wire) (S := S₂.Wire) a qv (Slots.scale^n) (label qt)
    change ((if (∀ i : F, (fun _ : F => false) i = false) ∧
        (∀ i, qu i = false) ∧ (∀ i : D, (fun _ : D => false) i = false)
        then Slots.scale^n else 0) *
        (Slots.scale^(k+1) * ((↑(∑ b : (ZMod (4*2^k))ˣ,
          fourierEstimatorWeight k s m.val b.val *
          fourierEstimatorWeight k s (m.val * maskModulusLayout k
            (wordResidue (wordValue (wordEquiv n (wordValue x + wordValue qt)))))
            (b.val * maskModulusLayout k (wordResidue (wordValue (wordEquiv n (wordValue x + wordValue qt)))))) : ℂ) *
          (maskSampleSupportKet n R₁.Wire S₁.Wire (Slots.scale^n) (-1) a (maskCleanResourceWord a qg) *
           maskSampleSupportKet n R₂.Wire S₂.Wire (Slots.scale^n)
            (wordResidue (wordValue (wordEquiv n (wordValue x + wordValue qt)))) a
            (maskCleanResourceWord a qv))))) = _
    rw [rr,readg,readv,gr]
    simp only [tensor,cleanInput,NativeBank.basis,Function.comp_def,cleanQ,ite_and,
      implies_true,true_and,and_true]
    dsimp only [ψ,weight,qt,qg,qv,n]
    by_cases h₁ : ∀ i : Fin (k+2), q (.inl (.inr i)) = false <;>
      by_cases h₂ : (fun i : P' => q (.inr (.inl i))) = (fun _ => false) <;>
      by_cases h₃ : ∀ i : Q', q (.inr (.inr (.inr i))) = false <;>
      simp only [h₁,h₂,h₃,implies_true,ite_true,ite_false,ite_self,one_mul,mul_one,zero_mul,mul_zero] <;> ring
  have localWord : y ∘ Sum.inl ∘ ports ∘ e ∘ Sum.inl =
      Sum.elim (Sum.elim (Sum.elim t v) (fun _ => false))
        (Sum.elim (fun _ => false) (Sum.elim g (fun _ => false))) := by
    funext j
    rcases j with (((j|j)|j)|(j|(j|j))) <;> rfl
  change tensor (cleanInput (A := Fin n) (fun w : Words n → Bool =>
      ψ (w ∘ Sum.inl) * wordCharacter n (Slots.scale^n)
        (label (w ∘ Sum.inl) - wordResidue (wordValue (w ∘ Sum.inl))) (w ∘ Sum.inr)))
      (tensor (NativeBank.basis (fun _ : P' => false)) (cleanInput (A := Q') (gradient n)))
      (y ∘ Sum.inl ∘ ports ∘ e ∘ Sum.inl) = _
  rw [localWord]
  simp [tensor,cleanInput,NativeBank.basis,Function.comp_def,lab,ψ,weight,label,wordResidue_add]
  ring

theorem native_mask_prepared_unmasked_coefficient_with_sector :
    ∃ B : ℕ, ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (middle : Program (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire)),
      depth middle ≤ B ∧
      MaskWiredRetainedSector k s A R R₁ S₁ R₂ S₂ middle ∧
      MaskPreparedUnmaskedCoefficients k s A R R₁ S₁ R₂ S₂ middle := by
  obtain ⟨B,_,_,h⟩ := native_mask_prepared_unmasked_coefficient_with_sector_width
  refine ⟨B,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,middle,depthBound,_,sector,act⟩ := h k s
  exact ⟨A,R,R₁,S₁,R₂,S₂,middle,depthBound,sector,act⟩

theorem native_mask_prepared_unmasked_coefficient :
    ∃ B : ℕ, ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (middle : Program (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire)),
      depth middle ≤ B ∧
      MaskPreparedUnmaskedCoefficients k s A R R₁ S₁ R₂ S₂ middle := by
  obtain ⟨B,h⟩ := native_mask_prepared_unmasked_coefficient_with_sector
  refine ⟨B,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,middle,d,_,coeff⟩ := h k s
  exact ⟨A,R,R₁,S₁,R₂,S₂,middle,d,coeff⟩

private theorem mask_hadamard_zero_coefficient (n : ℕ) (ψ : Ket (Fin n)) :
    run [Seed.Native.allH n] ψ (fun _ => false) =
      Slots.scale^n * ∑ t : Fin n → Bool, ψ t := by
  classical
  have expand : ψ = ∑ t : Fin n → Bool, ψ t • NativeBank.basis t := by
    funext x
    simp [NativeBank.basis,Finset.sum_apply,mul_ite]
  conv_lhs => rw [← linearRun_apply,expand,map_sum]
  simp [map_smul,Finset.sum_apply,linearRun_apply,run_singleton,
    Seed.Native.hadamard_basis,Seed.Native.character,Slots.phase,Finset.mul_sum,mul_comm]

open scoped InnerProductSpace in
private theorem mask_odd_inverse_coefficient (n : ℕ) (odd : Program (Words (n+1)))
    (h : run odd (NativeBank.basis (fun _ => false)) = fun x =>
      if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet n (x ∘ Sum.inl) else 0)
    (ψ : Ket (Words (n+1))) :
    run (Inverse.compact odd) ψ (fun _ => false) =
      ∑ a : Fin (n+1) → Bool, star (oddMaskKet n a) * ψ (Sum.elim a a) := by
  classical
  have act (p : Program (Words (n+1))) (φ : Ket (Words (n+1))) :
      Manuscript.nativeIsometry p (WithLp.toLp 2 φ) = WithLp.toLp 2 (run p φ) := by
    ext x
    exact Manuscript.nativeIsometry_apply p _ x
  have eq := mask_native_inverse_overlap odd (WithLp.toLp 2 (NativeBank.basis fun _ => false))
    (WithLp.toLp 2 ψ)
  rw [act,act,h,PiLp.inner_apply,PiLp.inner_apply] at eq
  have left : ∑ i : Words (n+1) → Bool,
      ⟪NativeBank.basis (fun _ => false) i, run (Inverse.compact odd) ψ i⟫_ℂ =
      run (Inverse.compact odd) ψ (fun _ => false) := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [NativeBank.basis]
    · intro i _ hi
      simp [NativeBank.basis,hi]
    · simp
  change _ = ∑ i : Words (n+1) → Bool,
    ⟪(if i ∘ Sum.inl = i ∘ Sum.inr then oddMaskKet n (i ∘ Sum.inl) else 0), ψ i⟫_ℂ at eq
  rw [← left,eq]
  let e := Equiv.sumArrowEquivProdArrow (Fin (n+1)) (Fin (n+1)) Bool
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · change ⟪(if a = a then oddMaskKet n a else 0), ψ (Sum.elim a a)⟫_ℂ = _
    simp [RCLike.inner_apply,mul_comm]
  · intro b _ hb
    change ⟪(if a = b then oddMaskKet n a else 0), ψ (Sum.elim a b)⟫_ℂ = 0
    simp [Ne.symm hb]
  · simp

/-- The placed masked program. The supplied stage programs carry their
own semantic certificates. After unmasking, the odd copies are erased,
the additive mask receives the final Hadamards, and the Fourier word is
swapped into the original logical input wires. -/
def maskRoutedProgram {n s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U] [DecidableEq D]
    (additive : Program (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D))
    (odd : Program (Words n))
    (prepare unmask : Program (MaskFourierSpine n ⊕ (F ⊕ U)))
    (middle : Program (MaskWiredCore n s A R R₁ S₁ R₂ S₂)) :
    Program (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D) :=
  let ports := maskOddPorts n s A R R₁ S₁ R₂ S₂ F U D
  let t := maskAdditiveWordPorts n s A R R₁ S₁ R₂ S₂ F U D
  additive ++ Manuscript.Pair.placeProg ports odd ++
    parallel (maskEstimatorWithFourier prepare unmask middle) ([] : Program D) ++
    Manuscript.Pair.placeProg ports (Inverse.compact odd) ++
    Manuscript.Pair.placeProg t [Seed.Native.allH n] ++
    Manuscript.Pair.placeProg (maskOutputPorts n s A R R₁ S₁ R₂ S₂ F U D)
      Reversible.swapRegisters

/-- Evaluate the actual routed output tail at an arbitrary test word with
zero mask registers. In particular the catalyst bits of the test are free.
Each term reads just the matching pair of odd mask words. -/
theorem mask_routed_tail_coefficient {k s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype F] [Fintype U] [Fintype D]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U] [DecidableEq D]
    (odd : Program (Words (k+1)))
    (h : run odd (NativeBank.basis (fun _ => false)) = fun x =>
      if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet k (x ∘ Sum.inl) else 0)
    (ψ : Ket (MaskRoutedWire (k+1) s A R R₁ S₁ R₂ S₂ F U ⊕ D))
    (y : _ → Bool) :
    let a := maskOddPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D
    let t := maskAdditiveWordPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D
    let o := maskOutputPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D
    let z := Manuscript.Pair.glue o (Reversible.swapWord (y ∘ o)) y
    y ∘ a = (fun _ => false) →
    y ∘ t = (fun _ => false) →
    run (Manuscript.Pair.placeProg a (Inverse.compact odd) ++
      Manuscript.Pair.placeProg t [Seed.Native.allH (k+1)] ++
      Manuscript.Pair.placeProg o Reversible.swapRegisters) ψ y =
      Slots.scale^(k+1) * ∑ m : Fin (k+1) → Bool, ∑ b : Fin (k+1) → Bool,
        star (oddMaskKet k b) *
          ψ (Manuscript.Pair.glue a (Sum.elim b b) (Manuscript.Pair.glue t m z)) := by
  dsimp only
  intro ha ht
  have ha' (m : Fin (k+1) → Bool) :
      (Manuscript.Pair.glue (maskAdditiveWordPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D) m
        (Manuscript.Pair.glue (maskOutputPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D)
          (Reversible.swapWord (y ∘ maskOutputPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D)) y)) ∘
        maskOddPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D = (fun _ => false) := by
    funext j
    rw [Function.comp_apply, Manuscript.Pair.glue_out, Manuscript.Pair.glue_out]
    · exact congrFun ha j
    · rintro ⟨i,hi⟩
      rcases i with i|i <;> rcases j with j|j <;> cases hi
    · rintro ⟨i,hi⟩
      rcases j with j|j <;> cases hi
  have ht' :
      (Manuscript.Pair.glue (maskOutputPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D)
        (Reversible.swapWord (y ∘ maskOutputPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D)) y) ∘
        maskAdditiveWordPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D = (fun _ => false) := by
    funext j
    rw [Function.comp_apply, Manuscript.Pair.glue_out]
    · exact congrFun ht j
    · rintro ⟨i,hi⟩
      rcases i with i|i <;> cases hi
  rw [run_append,Manuscript.Pair.placeProg_apply,Reversible.swap_action,
    run_append,Manuscript.Pair.placeProg_apply,ht',mask_hadamard_zero_coefficient]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [Manuscript.Pair.placeProg_apply,ha',mask_odd_inverse_coefficient k odd h]

open scoped InnerProductSpace in
theorem mask_native_inverse_basis_coefficient
    {W : Type} [Fintype W] [DecidableEq W] (p : Program W) (x y : W → Bool) :
    run (Inverse.compact p) (NativeBank.basis y) x =
      star (run p (NativeBank.basis x) y) := by
  classical
  have act (p : Program W) (φ : Ket W) :
      Manuscript.nativeIsometry p (WithLp.toLp 2 φ) = WithLp.toLp 2 (run p φ) := by
    ext j
    exact Manuscript.nativeIsometry_apply p _ j
  have inner (w : W → Bool) (φ : Ket W) :
      ⟪(WithLp.toLp 2 (NativeBank.basis w) : ObliviousAA.RegisterKet W),
          WithLp.toLp 2 φ⟫_ℂ = φ w := by
    rw [PiLp.inner_apply,Finset.sum_eq_single w]
    · simp [NativeBank.basis]
    · intro j _ hj
      simp [NativeBank.basis,hj]
    · simp
  have eq := mask_native_inverse_overlap p (WithLp.toLp 2 (NativeBank.basis x))
    (WithLp.toLp 2 (NativeBank.basis y))
  rw [act,act,inner,← inner_conj_symm,inner] at eq
  exact eq

/-- The actual reverse tail on a computational word with blank masks
introduces precisely the additive and coherent duplicated odd masks.
All other work coordinates are unchanged except for the output swap. -/
theorem mask_routed_reverse_tail_basis {k s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype F] [Fintype U] [Fintype D]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U] [DecidableEq D]
    (odd : Program (Words (k+1)))
    (h : run odd (NativeBank.basis (fun _ => false)) = fun x =>
      if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet k (x ∘ Sum.inl) else 0)
    (y : MaskRoutedWire (k+1) s A R R₁ S₁ R₂ S₂ F U ⊕ D → Bool) :
    let a := maskOddPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D
    let t := maskAdditiveWordPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D
    let o := maskOutputPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D
    let tail := Manuscript.Pair.placeProg a (Inverse.compact odd) ++
      Manuscript.Pair.placeProg t [Seed.Native.allH (k+1)] ++
      Manuscript.Pair.placeProg o Reversible.swapRegisters
    let z := Manuscript.Pair.glue o (Reversible.swapWord (y ∘ o)) y
    y ∘ a = (fun _ => false) →
    y ∘ t = (fun _ => false) →
    run (Inverse.compact tail) (NativeBank.basis y) =
      Slots.scale^(k+1) • ∑ m : Fin (k+1) → Bool, ∑ b : Fin (k+1) → Bool,
        oddMaskKet k b •
          NativeBank.basis (Manuscript.Pair.glue a (Sum.elim b b) (Manuscript.Pair.glue t m z)) := by
  classical
  dsimp only
  intro ha ht
  funext x
  rw [mask_native_inverse_basis_coefficient,mask_routed_tail_coefficient odd h _ y ha ht]
  have re : star Slots.scale = Slots.scale := by simp [Slots.scale]
  simp only [star_mul,star_pow,re,star_sum,star_star,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro b _
  simp [NativeBank.basis,eq_comm]

/-- The coefficient of the complete routed program reduces to the two
physical mask sums of the ket just after Fourier unmasking. -/
theorem mask_routed_program_coefficient {k s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype F] [Fintype U] [Fintype D]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U] [DecidableEq D]
    (odd : Program (Words (k+1)))
    (h : run odd (NativeBank.basis (fun _ => false)) = fun x =>
      if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet k (x ∘ Sum.inl) else 0)
    (additive : Program (MaskRoutedWire (k+1) s A R R₁ S₁ R₂ S₂ F U ⊕ D))
    (prepare unmask : Program (MaskFourierSpine (k+1) ⊕ (F ⊕ U)))
    (middle : Program (MaskWiredCore (k+1) s A R R₁ S₁ R₂ S₂))
    (ψ : Ket (MaskRoutedWire (k+1) s A R R₁ S₁ R₂ S₂ F U ⊕ D))
    (y : _ → Bool) :
    let a := maskOddPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D
    let t := maskAdditiveWordPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D
    let o := maskOutputPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D
    let body := run (parallel (maskEstimatorWithFourier prepare unmask middle) ([] : Program D))
      (run (Manuscript.Pair.placeProg a odd) (run additive ψ))
    let z := Manuscript.Pair.glue o (Reversible.swapWord (y ∘ o)) y
    y ∘ a = (fun _ => false) →
    y ∘ t = (fun _ => false) →
    run (maskRoutedProgram additive odd prepare unmask middle) ψ y =
      Slots.scale^(k+1) * ∑ m : Fin (k+1) → Bool, ∑ b : Fin (k+1) → Bool,
        star (oddMaskKet k b) *
          body (Manuscript.Pair.glue a (Sum.elim b b) (Manuscript.Pair.glue t m z)) := by
  dsimp only
  intro ha ht
  have eq := mask_routed_tail_coefficient odd h
    (run (parallel (maskEstimatorWithFourier prepare unmask middle) ([] : Program D))
      (run (Manuscript.Pair.placeProg (maskOddPorts (k+1) s A R R₁ S₁ R₂ S₂ F U D) odd)
        (run additive ψ))) y ha ht
  simpa only [maskRoutedProgram,run_append] using eq

/-- Normalization of the physical additive and odd multiplicative
Hadamard masks in the word lengths used by the concrete decoder. -/
theorem mask_native_uniform_normalization (k : ℕ) :
    let c := Slots.scale^(k+2) * Slots.scale^(k+1)
    star c * c = ((Fintype.card (ZMod (4*2^k)) : ℂ) *
      (Fintype.card (ZMod (4*2^k))ˣ : ℂ))⁻¹ := by
  dsimp only
  have modSize : (4*2^k : ℕ) = 2^(k+2) := by
    rw [pow_add]
    norm_num
    omega
  have units : Fintype.card (ZMod (4*2^k))ˣ = 2^(k+1) := by
    rw [ZMod.card_units_eq_totient,modSize,show k+2 = (k+1)+1 by omega,
      Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  change (starRingEnd ℂ) (Slots.scale^(k+2) * Slots.scale^(k+1)) *
    (Slots.scale^(k+2) * Slots.scale^(k+1)) = _
  rw [ZMod.card,units,modSize,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
    norm_mul,mul_pow,mask_uniform_weight,mask_uniform_weight]
  push_cast
  simp [one_div,mul_comm]

/-- Normalize the physical mask sum and remove the additive translation.
The coefficient is the same `maskScalar` used for dyadic completion. -/
theorem mask_native_weight_sum (k s : ℕ) (x : Fin (k+2) → Bool) :
    let c := Slots.scale^(k+2) * Slots.scale^(k+1)
    (star c * c) * (∑ t : Fin (k+2) → Bool, ∑ m : (ZMod (4*2^k))ˣ,
      (↑(∑ b : (ZMod (4*2^k))ˣ,
        fourierEstimatorWeight k s m.val b.val *
        fourierEstimatorWeight k s
          (m.val * maskModulusLayout k (wordResidue (wordValue x + wordValue t)))
          (b.val * maskModulusLayout k (wordResidue (wordValue x + wordValue t)))) : ℂ)) =
      (maskScalar (fourierEstimatorWeight k s) : ℂ) := by
  let n := k+2
  let e : (Fin n → Bool) ≃ ZMod (4*2^k) :=
    (Equiv.ofBijective (fun w : Fin n → Bool => wordResidue (wordValue w)) (by
      constructor
      · intro a b h
        exact (wordEquiv n).symm.injective (mask_wordResidue_injective n h)
      · intro a
        refine ⟨wordEquiv n (BitVec.ofNat n a.val),?_⟩
        change wordResidue ((wordEquiv n).symm (wordEquiv n _)) = _
        rw [Equiv.symm_apply_apply]
        have hv : (BitVec.ofNat n a.val).toNat = a.val := Nat.mod_eq_of_lt (ZMod.val_lt _)
        rw [wordResidue,hv,ZMod.natCast_zmod_val])).trans (maskModulusLayout k).toEquiv
  have eq (t : Fin n → Bool) :
      maskModulusLayout k (wordResidue (wordValue x + wordValue t)) = e x + e t := by
    change _ = maskModulusLayout k (wordResidue (wordValue x)) +
      maskModulusLayout k (wordResidue (wordValue t))
    rw [wordResidue_add,map_add]
  dsimp only
  rw [mask_native_uniform_normalization]
  simp only [eq,← Complex.ofReal_sum]
  change _ * (↑(∑ t, maskedWeight (fourierEstimatorWeight k s) (e x + e t)) : ℂ) = _
  rw [e.sum_comp (fun t => maskedWeight (fourierEstimatorWeight k s) (e x + t)),
    maskedWeight_translate]
  simp [maskScalar,div_eq_mul_inv,mul_comm]

/-- The logical output port is the original quotient word after the
final swap. Only that word and the supplied gradient are excluded
from the work-only projection. -/
def maskRoutedCatalystPorts (n s : ℕ) (A R R₁ S₁ R₂ S₂ F U D : Type) :
    Words n ↪ (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D) where
  toFun
    | .inl i => .inl (.inl (.inl (.inl (.inl (.inr (.inl i))))))
    | .inr i => .inl (.inl (.inl (.inr (.inl (.inr (.inr (.inl i)))))))
  inj' := by rintro (i|i) (j|j) h <;> cases h <;> rfl

/-- The initialized prefix is the logical ket and supplied gradient
with zero on the complement of the two retained registers. -/
theorem mask_prefix_input_eq_clean {n s : ℕ} {A R R₁ S₁ R₂ S₂ P Q U D : Type}
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype P] [Fintype Q] [Fintype U] [Fintype D]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq P] [DecidableEq Q]
    [DecidableEq U] [DecidableEq D]
    (ψ : Ket (Fin n)) :
    let F := MaskPhasePrivate n P Q
    let c := maskRoutedCatalystPorts n s A R R₁ S₁ R₂ S₂ F U D
    letI := Fintype.ofFinite (Manuscript.Pair.PlaceOut c)
    maskPrefixInput maskPrefixZeroSpectator ψ =
      relabel (Manuscript.Pair.placeEquiv c) (cleanInput (tensor ψ (gradient n))) := by
  classical
  dsimp only
  let F := MaskPhasePrivate n P Q
  let W := MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D
  let c := maskRoutedCatalystPorts n s A R R₁ S₁ R₂ S₂ F U D
  let t := maskAdditivePorts n s A R R₁ S₁ R₂ S₂ F U D
  let a := maskOddPorts n s A R R₁ S₁ R₂ S₂ F U D
  let p := maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U
  let e := maskFourierRoute n P Q U
  let active : MaskPhaseWire n P Q → W := Sum.inl ∘ p ∘ e ∘ Sum.inl
  funext y
  let H := ∀ j, j ∉ Set.range t → j ∉ Set.range a → j ∉ Set.range active → y j = false
  let J := ∀ j, j ∉ Set.range c → y j = false
  let rest := y ∘ active ∘ maskPrepareRestPort
  let F₀ := ∀ j : Fin n ⊕ Fin n, rest (.inl j) = false
  let P₀ := ∀ j : P, rest (.inr (.inl j)) = false
  let Q₀ := ∀ j : Q, rest (.inr (.inr (.inr j))) = false
  let A₀ := ∀ j, y (a j) = false
  let D₀ := ∀ j : D, y (t (.inr j)) = false
  let T₀ := ∀ j : Fin n, y (t (.inl (.inl j))) = false
  have guard : J ↔ H ∧ F₀ ∧ P₀ ∧ Q₀ ∧ A₀ ∧ D₀ ∧ T₀ := by
    constructor
    · intro h
      refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · intro j ht _ hp
        apply h j
        rintro ⟨i,rfl⟩
        rcases i with i|i
        · exact ht ⟨.inl (.inr i),rfl⟩
        · exact hp ⟨.inr (.inr (.inl i)),rfl⟩
      · intro j
        apply h
        rintro ⟨i,hi⟩
        rcases i with i|i <;> rcases j with j|j <;> cases hi
      · intro j
        apply h
        rintro ⟨(i|i),hi⟩ <;> cases hi
      · intro j
        apply h
        rintro ⟨(i|i),hi⟩ <;> cases hi
      · intro j
        apply h
        rintro ⟨(i|i),hi⟩ <;> rcases j with j|j <;> cases hi
      · intro j
        apply h
        rintro ⟨(i|i),hi⟩ <;> cases hi
      · intro j
        apply h
        rintro ⟨(i|i),hi⟩ <;> cases hi
    · rintro ⟨h,hf,hp,hq,ha,hd,ht⟩ j hj
      by_cases it : j ∈ Set.range t
      · obtain ⟨((i|i)|i),rfl⟩ := it
        · exact ht i
        · exact (hj ⟨.inl i,rfl⟩).elim
        · exact hd i
      by_cases ia : j ∈ Set.range a
      · obtain ⟨i,rfl⟩ := ia
        exact ha i
      by_cases ip : j ∈ Set.range active
      · obtain ⟨(((i|i)|i)|(i|(i|i))),rfl⟩ := ip
        · exact (hj ⟨.inl i,rfl⟩).elim
        · exact hf (.inl i)
        · exact hf (.inr i)
        · exact hp i
        · exact (hj ⟨.inr i,rfl⟩).elim
        · exact hq i
      exact h j it ia ip
  letI := Fintype.ofFinite (Manuscript.Pair.PlaceOut c)
  let r := Manuscript.Pair.placeEquiv c
  have read : (y ∘ r) ∘ Sum.inl = y ∘ c := by
    funext j
    simp [r,Function.comp_def]
  have work : (∀ i : Manuscript.Pair.PlaceOut c, (y ∘ r) (.inr i) = false) ↔ J := by
    constructor
    · intro h j hj
      simpa [r,Function.comp_def] using h ⟨j,hj⟩
    · intro h i
      simpa [r,Function.comp_def] using h i.1 i.2
  change _ = cleanInput (tensor ψ (gradient n)) (y ∘ r)
  rw [cleanInput]
  simp only [work,read,tensor]
  have restAmp : maskPrepareRestKet rest =
      maskTest F₀ * maskTest P₀ * maskTest Q₀ * gradient n ((y ∘ c) ∘ Sum.inr) := by
    simp only [maskPrepareRestKet,tensor,cleanInput,NativeBank.basis,funext_iff,Function.comp_def]
    change (if F₀ then 1 else 0) * ((if P₀ then 1 else 0) *
      (if Q₀ then gradient n ((y ∘ c) ∘ Sum.inr) else 0)) = _
    simp only [maskTest_mul,mul_one]
    ring <;> rfl
  change (maskPrefixZeroSpectator y * maskPrepareRestKet rest) *
    NativeBank.basis (fun _ => false) (y ∘ a) *
    cleanInput (A := D) (tensor (NativeBank.basis (fun _ : Fin n => false)) ψ) (y ∘ t) = _
  rw [restAmp]
  have outAmp : cleanInput (A := D) (tensor (NativeBank.basis (fun _ : Fin n => false)) ψ) (y ∘ t) =
       maskTest D₀ * maskTest T₀ * ψ ((y ∘ c) ∘ Sum.inl) := by
    simp only [cleanInput,tensor,NativeBank.basis,funext_iff]
    change (if D₀ then (if T₀ then 1 else 0) * ψ ((y ∘ c) ∘ Sum.inl) else 0) = _
    simp only [maskTest_mul,mul_one]
    ring
  have oddAmp : NativeBank.basis (fun _ => false) (y ∘ a) = maskTest A₀ := by
    simp only [NativeBank.basis,funext_iff,maskTest_mul,mul_one]
    rfl
  have untouched : maskPrefixZeroSpectator y = maskTest H := by
    unfold maskPrefixZeroSpectator
    simp only [maskTest_mul,mul_one]
    rfl
  rw [outAmp,oddAmp,untouched]
  simp only [maskTest_mul,guard,maskTest_and]
  ring

/-- The clean output word used in the routed coefficient is the
logical and catalyst word with zero on every work wire. -/
theorem mask_routed_clean_output_word (n s : ℕ) (A R R₁ S₁ R₂ S₂ F U D : Type)
    (v g : Fin n → Bool) :
    let W := MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D
    let o := maskOutputPorts n s A R R₁ S₁ R₂ S₂ F U D
    let c := maskRoutedCatalystPorts n s A R R₁ S₁ R₂ S₂ F U D
    let blank := fun _ : Fin n => false
    let coreTest := Sum.elim (fun _ => false) (Sum.elim
      (maskCleanResourceWord (R := R₁) (S := S₁) blank g)
      (maskCleanResourceWord (R := R₂) (S := S₂) blank v))
    let beforeSwap : W → Bool := Sum.elim (Sum.elim (Sum.elim coreTest blank) (fun _ => false))
      (fun _ => false)
    Manuscript.Pair.glue o (Sum.elim v blank) beforeSwap =
      Manuscript.Pair.glue c (Sum.elim v g) (fun _ => false) := by
  dsimp only
  let o := maskOutputPorts n s A R R₁ S₁ R₂ S₂ F U D
  let c := maskRoutedCatalystPorts n s A R R₁ S₁ R₂ S₂ F U D
  funext j
  rcases j with (((((j|(j|j))|j)|((j|j)|(j|(j|j)))|((j|j)|(j|(j|j))))|j)|j)|j
  all_goals first
    | change Manuscript.Pair.glue o _ _ (o (.inl j)) = Manuscript.Pair.glue c _ _ (c (.inl j))
      rw [Manuscript.Pair.glue_e,Manuscript.Pair.glue_e]
      rfl
    | change Manuscript.Pair.glue o _ _ (o (.inr j)) = _
      rw [Manuscript.Pair.glue_e,Manuscript.Pair.glue_out]
      · rfl
      · rintro ⟨(i|i),hi⟩ <;> cases hi
    | change _ = Manuscript.Pair.glue c _ _ (c (.inr j))
      rw [Manuscript.Pair.glue_e,Manuscript.Pair.glue_out]
      · rfl
      · rintro ⟨(i|i),hi⟩ <;> cases hi
    | rw [Manuscript.Pair.glue_out,Manuscript.Pair.glue_out]
      · rfl
      · rintro ⟨(i|i),hi⟩ <;> cases hi
      · rintro ⟨(i|i),hi⟩ <;> cases hi

private theorem mask_sum_odd_units (k : ℕ) (f : (Fin (k+2) → Bool) → ℂ) :
    (∑ a, star (oddMaskKet (k+1) a) * f a) =
      ∑ m : (ZMod (4*2^k))ˣ, star (Slots.scale^(k+1)) * f (maskUnitWordEquiv k m).val := by
  classical
  simp only [oddMaskKet]
  conv_lhs =>
    arg 2
    intro a
    rw [apply_ite star,ite_mul,star_zero,zero_mul]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun b : Fin (k+2) → Bool => b 0 = true) _ (fun x => by simp)]
  exact ((maskUnitWordEquiv k).sum_comp (fun a =>
    star (Slots.scale^(k+1)) * f a.val)).symm

/-- Clean basis coefficients of the entire routed native program. -/
def MaskRoutedBasisCoefficients (k s : ℕ) (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
    (middle : Program (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire)) : Prop :=
  ∀ {P Q P' Q' D : Type} [Fintype P] [Fintype Q] [Fintype P'] [Fintype Q'] [Fintype D]
    [DecidableEq P] [DecidableEq Q] [DecidableEq P'] [DecidableEq Q'] [DecidableEq D],
  ∀ (p : Program (Words (k+2) ⊕ D)) (odd : Program (Words (k+2)))
  (prepare unmask : Program (MaskFourierSpine (k+2) ⊕
    (MaskPhasePrivate (k+2) P Q ⊕ MaskPhasePrivate (k+2) P' Q')))
  (x g v : Fin (k+2) → Bool)
  (hp : ∀ ψ, run p (cleanInput (A := D)
    (tensor (NativeBank.basis (fun _ : Fin (k+2) => false)) ψ)) =
    cleanInput (A := D) (maskedAdditiveInput (k+2) ψ))
  (ho : run odd (NativeBank.basis (fun _ => false)) = fun x =>
    if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet (k+1) (x ∘ Sum.inl) else 0)
  (hprepare :
    ∀ (φ : Ket (MaskPhaseWire (k+2) P Q ⊕ (Fin (k+2) ⊕ MaskPhasePrivate (k+2) P' Q'))) (b : _ → Bool)
      (ψ : Ket (Fin (k+2))),
    let e := maskFourierRoute (k+2) P Q (MaskPhasePrivate (k+2) P' Q')
    let resources := tensor (NativeBank.basis (fun _ : P => false))
      (cleanInput (A := Q) (gradient (k+2)))
    let embed (χ : Ket (Words (k+2))) := tensor (cleanInput (A := Fin (k+2)) χ) resources
    Spectator.slice φ b = embed (tensor ψ (NativeBank.basis (fun _ : Fin (k+2) => false))) →
    Spectator.slice (relabel e.symm (run prepare (relabel e φ))) b =
      embed (maskFourierLift (k+2) ψ))
  (hunmask : ∀ (φ : Ket (MaskPhaseWire (k+2) P' Q' ⊕
      (Fin (k+2) ⊕ MaskPhasePrivate (k+2) P Q))) (b : _ → Bool)
      (scale : ℂ) (z : (Fin (k+2) → Bool) → ZMod (2^(k+2))) (ψ : Ket (Fin (k+2))),
    let e := (maskFourierRoute (k+2) P' Q' _).trans (maskFourierSwap (k+2) _ _)
    let resources := tensor (NativeBank.basis (fun _ : P' => false))
      (cleanInput (A := Q') (gradient (k+2)))
    let embed (χ : Ket (Words (k+2))) := tensor (cleanInput (A := Fin (k+2)) χ) resources
    Spectator.slice φ b = embed (fun x => ψ (x ∘ Sum.inl) *
      wordCharacter (k+2) scale (z (x ∘ Sum.inl)) (x ∘ Sum.inr)) →
    Spectator.slice (relabel e.symm (run unmask (relabel e φ))) b =
      embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter (k+2) scale
        (z (x ∘ Sum.inl)-wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr))),
  let n := k+2
  let PrepWork := MaskPhasePrivate n P Q
  let U := MaskPhasePrivate n P' Q'
  let a := maskOddPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire PrepWork U D
  let add := maskAdditivePorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire PrepWork U D
  let catalystPorts := maskRoutedCatalystPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire PrepWork U D
  let y := Manuscript.Pair.glue catalystPorts (Sum.elim v g) (fun _ => false)
  let input := maskPrefixInput (A := A.Wire) (R := R.Wire) (R₁ := R₁.Wire)
    (S₁ := S₁.Wire) (R₂ := R₂.Wire) (S₂ := S₂.Wire) (P := P) (Q := Q) (U := U)
    maskPrefixZeroSpectator (NativeBank.basis x)
  run (maskRoutedProgram (Manuscript.Pair.placeProg add p) odd prepare unmask middle) input y =
    (maskScalar (fourierEstimatorWeight k s) : ℂ) *
      wordCharacter n (Slots.scale^n) (wordResidue (wordValue x)) v * gradient n g

/-- The mask labels in the output tail agree with the canonical
matched sample words on the estimator layout. -/
theorem mask_routed_tail_coordinates {n s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    (v g : Fin n → Bool) :
    let a := maskOddPorts n s A R R₁ S₁ R₂ S₂ F U D
    let t := maskAdditiveWordPorts n s A R R₁ S₁ R₂ S₂ F U D
    let o := maskOutputPorts n s A R R₁ S₁ R₂ S₂ F U D
    let c := maskRoutedCatalystPorts n s A R R₁ S₁ R₂ S₂ F U D
    let y := Manuscript.Pair.glue c (Sum.elim v g) (fun _ => false)
    let z := Manuscript.Pair.glue o (Reversible.swapWord (y ∘ o)) y
    y ∘ a = (fun _ => false) ∧ y ∘ t = (fun _ => false) ∧
      ∀ (m b : Fin n → Bool),
        Manuscript.Pair.glue a (Sum.elim b b) (Manuscript.Pair.glue t m z) =
          Sum.elim (Sum.elim (Sum.elim
            (Sum.elim (fun _ => false) (Sum.elim (maskCleanResourceWord b g) (maskCleanResourceWord b v)))
            m) (fun _ => false)) (fun _ => false) := by
  dsimp only
  rw [← mask_routed_clean_output_word n s A R R₁ S₁ R₂ S₂ F U D v g]
  let W := MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D
  let a := maskOddPorts n s A R R₁ S₁ R₂ S₂ F U D
  let tPorts := maskAdditiveWordPorts n s A R R₁ S₁ R₂ S₂ F U D
  let o := maskOutputPorts n s A R R₁ S₁ R₂ S₂ F U D
  let coreTest (b : Fin n → Bool) : MaskWiredCore n s A R R₁ S₁ R₂ S₂ → Bool :=
    Sum.elim (fun _ => false) (Sum.elim
      (maskCleanResourceWord b g) (maskCleanResourceWord b v))
  let bodyWord (t b : Fin n → Bool) : W → Bool :=
    Sum.elim (Sum.elim (Sum.elim (coreTest b) t) (fun _ => false)) (fun _ => false)
  let beforeSwap := bodyWord (fun _ => false) (fun _ => false)
  let y := Manuscript.Pair.glue o (Sum.elim v (fun _ => false)) beforeSwap
  have ha : y ∘ a = (fun _ => false) := by
    funext j
    change Manuscript.Pair.glue o (Sum.elim v (fun _ => false)) beforeSwap _ = false
    rw [Manuscript.Pair.glue_out]
    · rcases j with j|j <;> rfl
    · rintro ⟨i,hi⟩
      rcases i with i|i <;> rcases j with j|j <;> cases hi
  have ht : y ∘ tPorts = (fun _ => false) := by
    funext j
    change Manuscript.Pair.glue o (Sum.elim v (fun _ => false)) beforeSwap _ = false
    rw [Manuscript.Pair.glue_out]
    · rfl
    · rintro ⟨(i|i),hi⟩ <;> cases hi
  have swap : Manuscript.Pair.glue o (Reversible.swapWord (y ∘ o)) y = beforeSwap := by
    funext i
    by_cases inside : i ∈ Set.range o
    · obtain ⟨j,rfl⟩ := inside
      rw [Manuscript.Pair.glue_e]
      change y (o (Sum.swap j)) = _
      rw [show y (o (Sum.swap j)) = Sum.elim v (fun _ => false) (Sum.swap j) from
        Manuscript.Pair.glue_e _ _ _ _]
      cases j <;> rfl
    · rw [Manuscript.Pair.glue_out _ _ _ _ inside]
      exact Manuscript.Pair.glue_out _ _ _ _ inside
  have write (t b : Fin n → Bool) :
      Manuscript.Pair.glue a (Sum.elim b b) (Manuscript.Pair.glue tPorts t beforeSwap) =
        bodyWord t b := by
    funext j
    rcases j with (((((j|(j|j))|j)|((j|j)|(j|(j|j)))|((j|j)|(j|(j|j))))|j)|j)|j
    all_goals first
      | change Manuscript.Pair.glue a _ _ (a (.inl j)) = _
        rw [Manuscript.Pair.glue_e]
        rfl
      | change Manuscript.Pair.glue a _ _ (a (.inr j)) = _
        rw [Manuscript.Pair.glue_e]
        rfl
      | change Manuscript.Pair.glue a _ _ (tPorts j) = _
        rw [Manuscript.Pair.glue_out,Manuscript.Pair.glue_e]
        · rfl
        · rintro ⟨(i|i),hi⟩ <;> cases hi
      | rw [Manuscript.Pair.glue_out,Manuscript.Pair.glue_out]
        · rfl
        · rintro ⟨i,hi⟩ <;> cases hi
        · rintro ⟨(i|i),hi⟩ <;> cases hi
  refine ⟨ha,ht,?_⟩
  intro m b
  rw [swap]
  exact write m b

/-- After reversing the output swap, the logical word lives on the
retained Fourier wires and the catalyst is still in the first support. -/
def maskReverseRetainedPorts (n s : ℕ) (A R R₁ S₁ R₂ S₂ F U D : Type) :
    Words n ↪ (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D) where
  toFun
    | .inl i => .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inl i)))))))
    | .inr i => .inl (.inl (.inl (.inr (.inl (.inr (.inr (.inl i)))))))
  inj' := by rintro (i|i) (j|j) h <;> cases h <;> rfl

/-- At fixed mask words, the reverse-tail term is the original output
ket transported to the retained wires, with clean work. -/
def maskReverseBodyInput {n s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    (t b : Fin n → Bool) : Ket (Words n) →ₗ[ℂ]
      Ket (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D) :=
  let ports := maskReverseRetainedPorts n s A R R₁ S₁ R₂ S₂ F U D
  let template := Sum.elim (Sum.elim (Sum.elim
    (Sum.elim (fun _ => false) (Sum.elim (maskCleanResourceWord b (fun _ => false))
      (maskCleanResourceWord b (fun _ => false)))) t) (fun _ => false)) (fun _ => false)
  let work := NativeBank.basis (fun j : Manuscript.Pair.PlaceOut ports => template j.1)
  { toFun := fun χ => relabel (Manuscript.Pair.placeEquiv ports) (tensor χ work)
    map_add' χ ξ := by funext w; simp [relabel,tensor,add_mul]
    map_smul' c χ := by funext w; simp [relabel,tensor,mul_assoc] }

private theorem mask_reverse_body_basis {n s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    (t b v g : Fin n → Bool) :
    maskReverseBodyInput (s := s) (A := A) (R := R) (R₁ := R₁) (S₁ := S₁)
        (R₂ := R₂) (S₂ := S₂) (F := F) (U := U) (D := D) t b (NativeBank.basis (Sum.elim v g)) =
      NativeBank.basis (Sum.elim (Sum.elim (Sum.elim
        (Sum.elim (fun _ => false) (Sum.elim (maskCleanResourceWord b g) (maskCleanResourceWord b v)))
        t) (fun _ => false)) (fun _ => false)) := by
  let ports := maskReverseRetainedPorts n s A R R₁ S₁ R₂ S₂ F U D
  let e := Manuscript.Pair.placeEquiv ports
  have eq :
      Sum.elim (Sum.elim v g) (fun j : Manuscript.Pair.PlaceOut ports =>
        Sum.elim (Sum.elim (Sum.elim (Sum.elim (fun _ => false)
          (Sum.elim (maskCleanResourceWord b (fun _ => false)) (maskCleanResourceWord b (fun _ => false))))
          t) (fun _ => false)) (fun _ => false) j.1) ∘ e.symm =
      Sum.elim (Sum.elim (Sum.elim (Sum.elim (fun _ => false)
        (Sum.elim (maskCleanResourceWord b g) (maskCleanResourceWord b v))) t)
        (fun _ => false)) (fun _ => false) := by
    funext j
    by_cases inPorts : j ∈ Set.range ports
    · obtain ⟨i,rfl⟩ := inPorts
      have atPort (i) : e.symm (ports i) = .inl i := by
        rw [Equiv.symm_apply_eq]
        exact (Manuscript.Pair.placeEquiv_inl _ _).symm
      rw [Function.comp_apply,atPort]
      rcases i with i|i <;> rfl
    · have outside : e.symm j = .inr ⟨j,inPorts⟩ := by
        rw [Equiv.symm_apply_eq]
        rfl
      rw [Function.comp_apply,outside]
      rcases j with (((((j|(j|j))|j)|((j|j)|(j|(j|j)))|((j|j)|(j|(j|j))))|j)|j)|j
      all_goals first | rfl | exact (inPorts ⟨.inl j,rfl⟩).elim | exact (inPorts ⟨.inr j,rfl⟩).elim
  change relabel e (tensor (NativeBank.basis (Sum.elim v g)) (NativeBank.basis _)) = _
  rw [← NativeBank.tensor_basis]
  funext w
  simp only [relabel,NativeBank.basis]
  have pull (a b : _ → Bool) : w ∘ e = Sum.elim a b ↔ w = Sum.elim a b ∘ e.symm := by
    constructor
    · intro h
      funext i
      simpa [Function.comp_def] using congrFun h (e.symm i)
    · intro h
      rw [h]
      funext i
      simp [Function.comp_def]
  have test := (pull (Sum.elim v g) _).trans (show (w = _) ↔ _ by rw [eq])
  split
  · rename_i h
    rw [if_pos (test.mp h)]
  · rename_i h
    rw [if_neg (fun eq => h (test.mpr eq))]

/-- The basis expansion of the reverse tail on the actual clean
output test. Each term has zero estimator data and private work,
with the original Fourier word in its retained register. -/
theorem mask_routed_reverse_tail_clean_basis {k s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype F] [Fintype U] [Fintype D]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U] [DecidableEq D]
    (odd : Program (Words (k+2)))
    (h : run odd (NativeBank.basis (fun _ => false)) = fun x =>
      if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet (k+1) (x ∘ Sum.inl) else 0)
    (v g : Fin (k+2) → Bool) :
    let n := k+2
    let a := maskOddPorts n s A R R₁ S₁ R₂ S₂ F U D
    let t := maskAdditiveWordPorts n s A R R₁ S₁ R₂ S₂ F U D
    let o := maskOutputPorts n s A R R₁ S₁ R₂ S₂ F U D
    let c := maskRoutedCatalystPorts n s A R R₁ S₁ R₂ S₂ F U D
    let y := Manuscript.Pair.glue c (Sum.elim v g) (fun _ => false)
    let reverseTail := Inverse.compact (Manuscript.Pair.placeProg o Reversible.swapRegisters) ++
      Inverse.compact (Manuscript.Pair.placeProg t [Seed.Native.allH n]) ++
      Inverse.compact (Manuscript.Pair.placeProg a (Inverse.compact odd))
    run reverseTail (NativeBank.basis y) =
      Slots.scale^n • ∑ t : Fin n → Bool, ∑ b : Fin n → Bool,
        oddMaskKet (k+1) b • NativeBank.basis
          (Sum.elim (Sum.elim (Sum.elim
            (Sum.elim (fun _ => false) (Sum.elim (maskCleanResourceWord b g) (maskCleanResourceWord b v)))
            t) (fun _ => false)) (fun _ => false)) := by
  dsimp only
  obtain ⟨ha,ht,write⟩ := mask_routed_tail_coordinates (s := s) (A := A) (R := R) (R₁ := R₁) (S₁ := S₁)
    (R₂ := R₂) (S₂ := S₂) (F := F) (U := U) (D := D) v g
  have inv := mask_routed_reverse_tail_basis odd h _ ha ht
  simp only [Inverse.compact_append,List.append_assoc] at inv ⊢
  simpa only [write] using inv

set_option maxHeartbeats 1500000 in
/-- The actual reverse tail on any ket of the logical and catalyst
words with blank work. It prepares the two masks coherently while
leaving the other work blank and routing the retained words. -/
theorem mask_routed_reverse_tail_vector {k s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype F] [Fintype U] [Fintype D]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U] [DecidableEq D]
    (odd : Program (Words (k+2)))
    (h : run odd (NativeBank.basis (fun _ => false)) = fun x =>
      if x ∘ Sum.inl = x ∘ Sum.inr then oddMaskKet (k+1) (x ∘ Sum.inl) else 0)
    (χ : Ket (Words (k+2))) :
    let n := k+2
    let a := maskOddPorts n s A R R₁ S₁ R₂ S₂ F U D
    let t := maskAdditiveWordPorts n s A R R₁ S₁ R₂ S₂ F U D
    let o := maskOutputPorts n s A R R₁ S₁ R₂ S₂ F U D
    let c := maskRoutedCatalystPorts n s A R R₁ S₁ R₂ S₂ F U D
    let e := Manuscript.Pair.placeEquiv c
    let reverseTail := Inverse.compact (Manuscript.Pair.placeProg o Reversible.swapRegisters) ++
      Inverse.compact (Manuscript.Pair.placeProg t [Seed.Native.allH n]) ++
      Inverse.compact (Manuscript.Pair.placeProg a (Inverse.compact odd))
    run reverseTail (relabel e (tensor χ (NativeBank.basis (fun _ => false)))) =
      Slots.scale^n • ∑ t : Fin n → Bool, ∑ b : Fin n → Bool,
        oddMaskKet (k+1) b • maskReverseBodyInput t b χ := by
  classical
  dsimp only
  let n := k+2
  let W := MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D
  let a := maskOddPorts n s A R R₁ S₁ R₂ S₂ F U D
  let tPorts := maskAdditiveWordPorts n s A R R₁ S₁ R₂ S₂ F U D
  let o := maskOutputPorts n s A R R₁ S₁ R₂ S₂ F U D
  let c := maskRoutedCatalystPorts n s A R R₁ S₁ R₂ S₂ F U D
  let e := Manuscript.Pair.placeEquiv c
  let reverseTail := Inverse.compact (Manuscript.Pair.placeProg o Reversible.swapRegisters) ++
    Inverse.compact (Manuscript.Pair.placeProg tPorts [Seed.Native.allH n]) ++
    Inverse.compact (Manuscript.Pair.placeProg a (Inverse.compact odd))
  let start : Ket (Words n) →ₗ[ℂ] Ket W :=
    { toFun := fun χ => relabel e (tensor χ (NativeBank.basis (fun _ => false)))
      map_add' χ ξ := by funext w; simp [relabel,tensor,add_mul]
      map_smul' c χ := by funext w; simp [relabel,tensor,mul_assoc] }
  let L := (linearRun reverseTail).comp start
  let Rmap : Ket (Words n) →ₗ[ℂ] Ket W := Slots.scale^n • ∑ t : Fin n → Bool,
    ∑ b : Fin n → Bool, oddMaskKet (k+1) b • maskReverseBodyInput t b
  have act (χ : Ket (Words n)) : Rmap χ =
      Slots.scale^n • ∑ t : Fin n → Bool, ∑ b : Fin n → Bool,
        oddMaskKet (k+1) b • maskReverseBodyInput t b χ := by
    simp only [Rmap,LinearMap.smul_apply,LinearMap.sum_apply]
  have basisEq (y : Words n → Bool) : L (NativeBank.basis y) = Rmap (NativeBank.basis y) := by
    let v := y ∘ Sum.inl
    let g := y ∘ Sum.inr
    have split : Sum.elim v g = y := by funext i; cases i <;> rfl
    have move : start (NativeBank.basis y) =
        NativeBank.basis (Manuscript.Pair.glue c y (fun _ => false)) := by
      change relabel e (tensor (NativeBank.basis y) (NativeBank.basis (fun _ => false))) = _
      rw [← NativeBank.tensor_basis]
      funext w
      simp only [NativeBank.basis,relabel]
      have pull : w ∘ e = Sum.elim y (fun _ => false) ↔
          w = Manuscript.Pair.glue c y (fun _ => false) := by
        change w ∘ e = Sum.elim y _ ↔ w = Sum.elim y _ ∘ e.symm
        constructor
        · intro h
          funext i
          simpa [Function.comp_def] using congrFun h (e.symm i)
        · intro h
          rw [h]
          funext i
          simp [Function.comp_def]
      split
      · rename_i h
        rw [if_pos (pull.mp h)]
      · rename_i h
        rw [if_neg (fun eq => h (pull.mpr eq))]
    simp only [L,LinearMap.comp_apply,linearRun_apply]
    rw [move,act,← split]
    simp only [mask_reverse_body_basis]
    exact mask_routed_reverse_tail_clean_basis odd h v g
  have expand : χ = ∑ y : Words n → Bool, χ y • NativeBank.basis y := by
    funext w
    simp [NativeBank.basis,Finset.sum_apply,mul_ite]
  have eq : L χ = Rmap χ := by
    rw [expand]
    simp only [map_sum,map_smul,basisEq]
  rw [act] at eq
  have start_eq : start χ = relabel e (tensor χ (NativeBank.basis (fun _ => false))) := rfl
  simp only [L,LinearMap.comp_apply,linearRun_apply,start_eq] at eq
  exact eq

/-- The entire routed program at the clean output word, including both
physical mask contractions and the output swap. -/
theorem native_mask_routed_basis_coefficient_with_sector_width :
    ∃ (B : ℕ) (w : ℕ → ℕ), AbsoluteCollapse.PolynomialWidth w ∧
      ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (middle : Program (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire)),
      depth middle ≤ B ∧
      Fintype.card (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire) ≤ w (k+s) ∧
      MaskWiredRetainedSector k s A R R₁ S₁ R₂ S₂ middle ∧
      MaskRoutedBasisCoefficients k s A R R₁ S₁ R₂ S₂ middle := by
  obtain ⟨B,w,poly,h⟩ := native_mask_prepared_unmasked_coefficient_with_sector_width
  refine ⟨B,w,poly,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,middle,depthBound,width,sector,act⟩ := h k s
  refine ⟨A,R,R₁,S₁,R₂,S₂,middle,depthBound,width,sector,?_⟩
  intro P Q P' Q' D _ _ _ _ _ _ _ _ _ _ p odd prepare unmask x g v hp ho hprepare hunmask
  dsimp only
  rw [← mask_routed_clean_output_word (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire
    (MaskPhasePrivate (k+2) P Q) (MaskPhasePrivate (k+2) P' Q') D v g]
  rw [← mask_native_weight_sum k s x]
  let n := k+2
  let F := MaskPhasePrivate n P Q
  let U := MaskPhasePrivate n P' Q'
  let W := MaskRoutedWire n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U ⊕ D
  let a := maskOddPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D
  let tPorts := maskAdditiveWordPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D
  let o := maskOutputPorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D
  let coreTest (b : Fin n → Bool) : MaskWiredCore n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire → Bool :=
    Sum.elim (fun _ => false) (Sum.elim
      (maskCleanResourceWord b g) (maskCleanResourceWord b v))
  let bodyWord (t b : Fin n → Bool) : W → Bool :=
    Sum.elim (Sum.elim (Sum.elim (coreTest b) t) (fun _ => false)) (fun _ => false)
  let beforeSwap := bodyWord (fun _ => false) (fun _ => false)
  let y := Manuscript.Pair.glue o (Sum.elim v (fun _ => false)) beforeSwap
  have ha : y ∘ a = (fun _ => false) := by
    funext j
    change Manuscript.Pair.glue o (Sum.elim v (fun _ => false)) beforeSwap _ = false
    rw [Manuscript.Pair.glue_out]
    · rcases j with j|j <;> rfl
    · rintro ⟨i,hi⟩
      rcases i with i|i <;> rcases j with j|j <;> cases hi
  have ht : y ∘ tPorts = (fun _ => false) := by
    funext j
    change Manuscript.Pair.glue o (Sum.elim v (fun _ => false)) beforeSwap _ = false
    rw [Manuscript.Pair.glue_out]
    · rfl
    · rintro ⟨(i|i),hi⟩ <;> cases hi
  have swap : Manuscript.Pair.glue o (Reversible.swapWord (y ∘ o)) y = beforeSwap := by
    funext i
    by_cases inside : i ∈ Set.range o
    · obtain ⟨j,rfl⟩ := inside
      rw [Manuscript.Pair.glue_e]
      change y (o (Sum.swap j)) = _
      rw [show y (o (Sum.swap j)) = Sum.elim v (fun _ => false) (Sum.swap j) from
        Manuscript.Pair.glue_e _ _ _ _]
      cases j <;> rfl
    · rw [Manuscript.Pair.glue_out _ _ _ _ inside]
      exact Manuscript.Pair.glue_out _ _ _ _ inside
  have write (t b : Fin n → Bool) :
      Manuscript.Pair.glue a (Sum.elim b b) (Manuscript.Pair.glue tPorts t beforeSwap) =
        bodyWord t b := by
    funext j
    rcases j with (((((j|(j|j))|j)|((j|j)|(j|(j|j)))|((j|j)|(j|(j|j))))|j)|j)|j
    all_goals first
      | change Manuscript.Pair.glue a _ _ (a (.inl j)) = _
        rw [Manuscript.Pair.glue_e]
        rfl
      | change Manuscript.Pair.glue a _ _ (a (.inr j)) = _
        rw [Manuscript.Pair.glue_e]
        rfl
      | change Manuscript.Pair.glue a _ _ (tPorts j) = _
        rw [Manuscript.Pair.glue_out,Manuscript.Pair.glue_e]
        · rfl
        · rintro ⟨(i|i),hi⟩ <;> cases hi
      | rw [Manuscript.Pair.glue_out,Manuscript.Pair.glue_out]
        · rfl
        · rintro ⟨i,hi⟩ <;> cases hi
        · rintro ⟨(i|i),hi⟩ <;> cases hi
  rw [mask_routed_program_coefficient odd ho _ _ _ _ _ y ha ht,swap]
  simp_rw [mask_sum_odd_units]
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro m _
  have actual := act p odd prepare unmask x t g v m hp ho hprepare hunmask
  dsimp only at actual
  rw [run_append] at actual
  have move := write t (maskUnitWordEquiv k m).val
  change _ * (_ * run (parallel (maskEstimatorWithFourier prepare unmask middle) ([] : Program D))
      (run (Manuscript.Pair.placeProg a odd) (run (Manuscript.Pair.placeProg
        (maskAdditivePorts n s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire F U D) p)
          (maskPrefixInput maskPrefixZeroSpectator (NativeBank.basis x))))
      (Manuscript.Pair.glue a (Sum.elim (maskUnitWordEquiv k m).val (maskUnitWordEquiv k m).val)
        (Manuscript.Pair.glue tPorts t beforeSwap))) = _
  rw [move,actual]
  have realScale : star Slots.scale = Slots.scale := by simp [Slots.scale]
  simp only [star_mul,star_pow,realScale]
  ring

theorem native_mask_routed_basis_coefficient_with_sector :
    ∃ B : ℕ, ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (middle : Program (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire)),
      depth middle ≤ B ∧
      MaskWiredRetainedSector k s A R R₁ S₁ R₂ S₂ middle ∧
      MaskRoutedBasisCoefficients k s A R R₁ S₁ R₂ S₂ middle := by
  obtain ⟨B,_,_,h⟩ := native_mask_routed_basis_coefficient_with_sector_width
  refine ⟨B,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,middle,depthBound,_,sector,act⟩ := h k s
  exact ⟨A,R,R₁,S₁,R₂,S₂,middle,depthBound,sector,act⟩

theorem native_mask_routed_basis_coefficient :
    ∃ B : ℕ, ∀ k s, ∃ (A R R₁ S₁ R₂ S₂ : Paper.Composition.Register)
      (middle : Program (MaskWiredCore (k+2) s A.Wire R.Wire R₁.Wire S₁.Wire R₂.Wire S₂.Wire)),
      depth middle ≤ B ∧
      MaskRoutedBasisCoefficients k s A R R₁ S₁ R₂ S₂ middle := by
  obtain ⟨B,h⟩ := native_mask_routed_basis_coefficient_with_sector
  refine ⟨B,fun k s => ?_⟩
  obtain ⟨A,R,R₁,S₁,R₂,S₂,middle,d,_,coeff⟩ := h k s
  exact ⟨A,R,R₁,S₁,R₂,S₂,middle,d,coeff⟩

/-- The compact inverse of the native masked program visits the same
physical stages in reverse order. The estimator's private registers
stay in place throughout this sequence. -/
theorem maskRoutedProgram_compact {n s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U] [DecidableEq D]
    (additive : Program (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D))
    (odd : Program (Words n))
    (prepare unmask : Program (MaskFourierSpine n ⊕ (F ⊕ U)))
    (middle : Program (MaskWiredCore n s A R R₁ S₁ R₂ S₂)) :
    let a := maskOddPorts n s A R R₁ S₁ R₂ S₂ F U D
    let t := maskAdditiveWordPorts n s A R R₁ S₁ R₂ S₂ F U D
    let o := maskOutputPorts n s A R R₁ S₁ R₂ S₂ F U D
    Inverse.compact (maskRoutedProgram additive odd prepare unmask middle) =
      Inverse.compact (Manuscript.Pair.placeProg o Reversible.swapRegisters) ++
      Inverse.compact (Manuscript.Pair.placeProg t [Seed.Native.allH n]) ++
      Inverse.compact (Manuscript.Pair.placeProg a (Inverse.compact odd)) ++
      Inverse.compact (parallel (maskEstimatorWithFourier prepare unmask middle) ([] : Program D)) ++
      Inverse.compact (Manuscript.Pair.placeProg a odd) ++ Inverse.compact additive := by
  simp only [maskRoutedProgram,Inverse.compact_append,List.append_assoc]

theorem maskEstimatorWithFourier_compact {n s : ℕ} {A R R₁ S₁ R₂ S₂ F U : Type}
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U]
    (prepare unmask : Program (MaskFourierSpine n ⊕ (F ⊕ U)))
    (middle : Program (MaskWiredCore n s A R R₁ S₁ R₂ S₂)) :
    let ports := maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U
    Inverse.compact (maskEstimatorWithFourier prepare unmask middle) =
      Inverse.compact (Manuscript.Pair.placeProg ports unmask) ++
      Inverse.compact (parallel (parallel middle ([] : Program (Fin n))) ([] : Program (F ⊕ U))) ++
      Inverse.compact (Manuscript.Pair.placeProg ports prepare) := by
  simp only [maskEstimatorWithFourier,Inverse.compact_append,List.append_assoc]

/-- The outer stages of the actual routed inverse preserve the supplied
gradient for every state already in its sector. The clean phase and
sample restrictions are needed only in the intervening inverse stages. -/
theorem mask_routed_outer_inverse_sector {n s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype F] [Fintype U] [Fintype D]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U] [DecidableEq D]
    (add : Program (Words n ⊕ D)) (odd : Program (Words n))
    (φ : Ket (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D)) :
    let a := maskOddPorts n s A R R₁ S₁ R₂ S₂ F U D
    let t := maskAdditiveWordPorts n s A R R₁ S₁ R₂ S₂ F U D
    let o := maskOutputPorts n s A R R₁ S₁ R₂ S₂ F U D
    let plus := maskAdditivePorts n s A R R₁ S₁ R₂ S₂ F U D
    let g := Function.Embedding.inr.trans (maskRoutedCatalystPorts n s A R R₁ S₁ R₂ S₂ F U D)
    let sector := MaskCatalystSector g (gradient n)
    sector φ →
    sector (run (Inverse.compact (Manuscript.Pair.placeProg o Reversible.swapRegisters) ++
      Inverse.compact (Manuscript.Pair.placeProg t [Seed.Native.allH n]) ++
      Inverse.compact (Manuscript.Pair.placeProg a (Inverse.compact odd))) φ) ∧
    sector (run (Inverse.compact (Manuscript.Pair.placeProg a odd) ++
      Inverse.compact (Manuscript.Pair.placeProg plus add)) φ) := by
  dsimp only
  intro h
  simp only [run_append]
  constructor
  · apply mask_disjoint_compact_preserves
    · rintro (i|i) j eq <;> cases eq
    apply mask_disjoint_compact_preserves
    · intro i j eq
      cases eq
    apply mask_disjoint_compact_preserves
    · rintro (i|i) j eq <;> cases eq
    exact h
  · apply mask_disjoint_compact_preserves
    · rintro ((i|i)|i) j eq <;> cases eq
    apply mask_disjoint_compact_preserves
    · rintro (i|i) j eq <;> cases eq
    exact h

theorem maskRoutedProgram_depth {n s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U] [DecidableEq D]
    (additive : Program (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D))
    (odd : Program (Words n))
    (prepare unmask : Program (MaskFourierSpine n ⊕ (F ⊕ U)))
    (middle : Program (MaskWiredCore n s A R R₁ S₁ R₂ S₂)) :
    depth (maskRoutedProgram additive odd prepare unmask middle) ≤
      depth additive + 5*depth odd + depth prepare + depth middle + depth unmask + 4 := by
  have inv := Inverse.compact_depth_le odd
  have par : depth (parallel (maskEstimatorWithFourier prepare unmask middle) ([] : Program D)) =
      depth prepare + depth middle + depth unmask := by
    rw [parallel_depth, maskEstimatorWithFourier_depth]
    exact Nat.max_zero _
  simp only [maskRoutedProgram,Manuscript.Pair.placeProg_eq,depth,List.length_append,
    List.length_map,Reversible.swapRegisters,List.length_cons,
    List.length_nil] at *
  omega


section ReverseUnmask

variable {n s : ℕ} {A R R₁ S₁ R₂ S₂ P Q F D : Type}

/-- The actual reverse-tail summand in the local chart of the unmasking
stage, with its idle quotient and preparation work blank. -/
theorem mask_reverse_body_unmask_chart [Fintype Q] (t b : Fin n → Bool)
    (ψ γ : Ket (Fin n)) :
    let U := MaskPhasePrivate n P Q
    let W := MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D
    let ports : (MaskFourierSpine n ⊕ (F ⊕ U)) ↪ W :=
      (maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U).trans Function.Embedding.inl
    let chart := (maskFourierRoute n P Q F).trans (maskFourierSwap n U F)
    let e := Manuscript.Pair.placeEquiv ports
    let template : W → Bool := Sum.elim (Sum.elim (Sum.elim
      (Sum.elim (fun _ => false) (Sum.elim (maskCleanResourceWord b (fun _ => false))
        (maskCleanResourceWord b (fun _ => false)))) t) (fun _ => false)) (fun _ => false)
    let resources := tensor (NativeBank.basis (fun _ : P => false)) (cleanInput (A := Q) γ)
    let χ := tensor (cleanInput (A := Fin n) (tensor (NativeBank.basis t) ψ)) resources
    maskReverseBodyInput t b (tensor ψ γ) =
      relabel e (tensor (relabel chart (tensor χ (NativeBank.basis (fun _ => false))))
        (NativeBank.basis (fun j : Manuscript.Pair.PlaceOut ports => template j.1))) := by
  classical
  dsimp only
  let U := MaskPhasePrivate n P Q
  let W := MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D
  let ports : (MaskFourierSpine n ⊕ (F ⊕ U)) ↪ W :=
    (maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U).trans Function.Embedding.inl
  let chart := (maskFourierRoute n P Q F).trans (maskFourierSwap n U F)
  let e := Manuscript.Pair.placeEquiv ports
  let retained := maskReverseRetainedPorts n s A R R₁ S₁ R₂ S₂ F U D
  let template : W → Bool := Sum.elim (Sum.elim (Sum.elim
    (Sum.elim (fun _ => false) (Sum.elim (maskCleanResourceWord b (fun _ => false))
      (maskCleanResourceWord b (fun _ => false)))) t) (fun _ => false)) (fun _ => false)
  let δ : (W → Bool) → ℂ := fun y => NativeBank.basis
    (fun j : Manuscript.Pair.PlaceOut retained => template j.1)
    (fun j => y j.1)
  funext y
  have work (w : W → Bool) :
      NativeBank.basis (fun j : Manuscript.Pair.PlaceOut retained => template j.1)
        (fun j => w j.1) = if ∀ j, j ∉ Set.range retained → w j = template j then 1 else 0 := by
    rw [NativeBank.basis]
    apply if_congr <;> try rfl
    · constructor
      · intro h j hj
        exact congrFun h ⟨j,hj⟩
      · intro h
        funext j
        exact h j.1 j.2
  change relabel (Manuscript.Pair.placeEquiv retained)
      (tensor (tensor ψ γ) (NativeBank.basis _)) y =
    relabel e (tensor (relabel chart (tensor (tensor
      (cleanInput (A := Fin n) (tensor (NativeBank.basis t) ψ))
      (tensor (NativeBank.basis (fun _ : P => false)) (cleanInput (A := Q) γ)))
      (NativeBank.basis (fun _ => false)))) (NativeBank.basis _)) y
  simp only [relabel,tensor,Function.comp_def,Manuscript.Pair.placeEquiv_inl,
    Manuscript.Pair.placeEquiv_inr]
  change ψ (fun j => y (retained (.inl j))) * γ (fun j => y (retained (.inr j))) * δ y = _
  rw [show δ y = _ from work y]
  -- Partition the blank-work test by the coordinates read in the unmask chart.
  let loc : MaskPhaseWire n P Q → Bool := fun j => y (ports (chart (.inl j)))
  let idle : Fin n ⊕ F → Bool := fun j => y (ports (chart (.inr j)))
  let spare : Manuscript.Pair.PlaceOut ports → Bool := fun j => y j.1
  change _ = (cleanInput (A := Fin n) (tensor (NativeBank.basis t) ψ)
      (loc ∘ Sum.inl) * (NativeBank.basis (fun _ : P => false) (loc ∘ Sum.inr ∘ Sum.inl) *
      cleanInput (A := Q) γ (loc ∘ Sum.inr ∘ Sum.inr)) *
      NativeBank.basis (fun _ => false) idle) *
      NativeBank.basis (fun j : Manuscript.Pair.PlaceOut ports => template j.1) spare
  have split : (∀ j, j ∉ Set.range retained → y j = template j) ↔
      (∀ j, loc (.inl (.inr j)) = false) ∧ (∀ j, loc (.inr (.inr (.inr j))) = false) ∧
      (loc ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl = t) ∧
      (loc ∘ Sum.inr ∘ Sum.inl = fun _ => false) ∧
      (idle = fun _ => false) ∧ (spare = fun j => template j.1) := by
    constructor
    · intro h
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · intro j
        apply h
        rintro ⟨(i|i),hi⟩ <;> cases hi
      · intro j
        apply h
        rintro ⟨(i|i),hi⟩ <;> cases hi
      · funext j
        apply h
        rintro ⟨(i|i),hi⟩ <;> cases hi
      · funext j
        apply h
        rintro ⟨(i|i),hi⟩ <;> cases hi
      · funext j
        rcases j with j|j <;> (apply h; rintro ⟨(i|i),hi⟩ <;> cases hi)
      · funext j
        apply h
        rintro ⟨(i|i),hi⟩
        · exact j.2 ⟨.inl (.inr (.inl i)),hi⟩
        · exact j.2 ⟨.inl (.inr (.inr i)),hi⟩
    · rintro ⟨h₁,h₂,ht,hp,hi,hs⟩ j hj
      obtain ⟨i,rfl⟩ := e.surjective j
      rcases i with i|i
      · obtain ⟨k,rfl⟩ := chart.surjective i
        change y (ports (chart k)) = _
        rcases k with ((((j|j)|j)|(j|(j|j)))|(j|j))
        · exact congrFun ht j
        · exact (hj ⟨.inl j,rfl⟩).elim
        · exact h₁ j
        · exact congrFun hp j
        · exact (hj ⟨.inr j,rfl⟩).elim
        · exact h₂ j
        · exact congrFun hi (.inl j)
        · exact congrFun hi (.inr j)
      · exact congrFun hs i
  rw [split]
  have readV : loc ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr =
      fun j => y (retained (.inl j)) := rfl
  have readG : loc ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl =
      fun j => y (retained (.inr j)) := rfl
  simp only [cleanInput,tensor,NativeBank.basis,Function.comp_apply]
  by_cases h₁ : ∀ j, loc (.inl (.inr j)) = false
  · by_cases h₂ : ∀ j, loc (.inr (.inr (.inr j))) = false
    · by_cases ht : ((loc ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inl = t
      · by_cases hp : loc ∘ Sum.inr ∘ Sum.inl = fun _ => false
        · by_cases hi : idle = fun _ => false
          · by_cases hs : spare = fun j => template j.1
            · have hv : ((loc ∘ Sum.inl) ∘ Sum.inl) ∘ Sum.inr = _ := readV
              have ht' : loc ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl = t := ht
              simp [h₁,h₂,ht,ht',hp,hi,hs,hv]
              exact Or.inl (congrArg γ readG.symm)
            · simp [hs]
          · simp [hi]
        · simp [hp]
      · have ht' : ¬ loc ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl = t := ht
        simp [h₁,h₂,ht,ht']
    · simp [h₂]
  · simp [h₁]

/-- On a retained character the inverse unmasking corrects the exponent
by adding the fixed mask, while returning the private work unchanged. -/
theorem mask_unmask_inverse_character [Fintype F] [Fintype Q]
    [DecidableEq F] [DecidableEq P] [DecidableEq Q]
    (unmask : Program (MaskFourierSpine n ⊕ (F ⊕ MaskPhasePrivate n P Q)))
    (σ : Ket (Fin n ⊕ F)) (t : Fin n → Bool) (scale : ℂ) (z : ZMod (2^n)) :
    let chart := (maskFourierRoute n P Q F).trans (maskFourierSwap n _ _)
    let resources := tensor (NativeBank.basis (fun _ : P => false))
      (cleanInput (A := Q) (gradient n))
    let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
    let shift := wordResidue (wordValue t)
    let v (a : ZMod (2^n)) := embed (tensor (NativeBank.basis t) (wordCharacter n scale a))
    (∀ (φ : Ket (MaskPhaseWire n P Q ⊕ (Fin n ⊕ F))) (y : (Fin n ⊕ F) → Bool)
        (ψ : Ket (Fin n)),
        Spectator.slice φ y = embed (tensor ψ (wordCharacter n scale (z+shift))) →
        Spectator.slice (relabel chart.symm (run unmask (relabel chart φ))) y =
          embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale
            (z+shift-wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr))) →
    run (Inverse.compact unmask) (relabel chart (tensor (v z) σ)) =
      relabel chart (tensor (v (z+shift)) σ) := by
  classical
  dsimp only
  intro act
  let chart := (maskFourierRoute n P Q F).trans (maskFourierSwap n _ _)
  let resources := tensor (NativeBank.basis (fun _ : P => false))
    (cleanInput (A := Q) (gradient n))
  let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
  let shift : ZMod (2^n) := wordResidue (wordValue t)
  let v (a : ZMod (2^n)) := embed (tensor (NativeBank.basis t) (wordCharacter n scale a))
  have asSlice (χ : Ket (MaskPhaseWire n P Q)) (y : Fin n ⊕ F → Bool) :
      Spectator.slice (tensor χ σ) y = fun x => χ x * σ y := by
    funext x
    rfl
  have embed_mul (χ : Ket (Words n)) (c : ℂ) :
      embed (fun x => χ x * c) = fun w => embed χ w * c := by
    funext w
    simp only [embed,tensor,cleanInput]
    split <;> simp [mul_right_comm]
  have pre (y : Fin n ⊕ F → Bool) :
      Spectator.slice (tensor (v (z+shift)) σ) y =
        embed (tensor (fun x => NativeBank.basis t x * σ y) (wordCharacter n scale (z+shift))) := by
    rw [asSlice,← embed_mul]
    congr 1
    funext x
    exact mul_right_comm _ _ _
  have unshift (y : Fin n ⊕ F → Bool) :
      (fun x : Words n → Bool => (NativeBank.basis t (x ∘ Sum.inl) * σ y) *
        wordCharacter n scale (z+shift-wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr)) =
      fun x => tensor (NativeBank.basis t) (wordCharacter n scale z) x * σ y := by
    funext x
    by_cases h : x ∘ Sum.inl = t
    · simp [tensor,NativeBank.basis,h,shift,mul_comm]
    · simp [tensor,NativeBank.basis,h]
  have forward : run unmask (relabel chart (tensor (v (z+shift)) σ)) =
      relabel chart (tensor (v z) σ) := by
    funext w
    let y := w ∘ chart ∘ Sum.inr
    let x := w ∘ chart ∘ Sum.inl
    have hs := act (tensor (v (z+shift)) σ) y (fun x => NativeBank.basis t x * σ y) (pre y)
    rw [unshift y] at hs
    change Spectator.slice (relabel chart.symm (run unmask
      (relabel chart (tensor (v (z+shift)) σ)))) y =
      embed (fun x => tensor (NativeBank.basis t) (wordCharacter n scale z) x * σ y) at hs
    rw [embed_mul] at hs
    have merge : Sum.elim x y = w ∘ chart := by funext j; cases j <;> rfl
    have cancel : Sum.elim x y ∘ chart.symm = w := by
      rw [merge]
      funext j
      simp [Function.comp_def]
    have atWord := congrFun hs x
    change run unmask (relabel chart (tensor (v (z+shift)) σ))
      (Sum.elim x y ∘ chart.symm) = v z x * σ y at atWord
    rw [cancel] at atWord
    exact atWord
  rw [← forward,Inverse.compact_cancel]

/-- The placed compact inverse acts by the local compact inverse and
keeps the entire placed spectator state. -/
theorem mask_place_inverse_tensor {I W : Type} [Fintype I] [DecidableEq I] [DecidableEq W]
    (ports : I ↪ W) (p : Program I) (χ : Ket I) (σ : Ket (Manuscript.Pair.PlaceOut ports)) :
    let e := Manuscript.Pair.placeEquiv ports
    run (Inverse.compact (Manuscript.Pair.placeProg ports p))
      (relabel e (tensor χ σ)) =
        relabel e (tensor (run (Inverse.compact p) χ) σ) := by
  dsimp only
  have onto : Function.Surjective (linearRun p) := by
    apply LinearMap.surjective_of_injective
    intro a b eq
    simp only [linearRun_apply] at eq
    simpa only [Inverse.compact_cancel] using congrArg (run (Inverse.compact p)) eq
  obtain ⟨ξ, hξ⟩ := onto χ
  rw [linearRun_apply] at hξ
  rw [← hξ,← Manuscript.Pair.placeProg_run,Inverse.compact_cancel,Inverse.compact_cancel]

/-- The first central inverse acts on the concrete reverse-tail state
without changing either mask or the clean work, and shifts the
retained Fourier label by the additive mask. -/
theorem mask_reverse_body_unmask_character [Fintype F] [Fintype P] [Fintype Q]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq P] [DecidableEq Q]
    [DecidableEq F] [DecidableEq D]
    (unmask : Program (MaskFourierSpine n ⊕ (F ⊕ MaskPhasePrivate n P Q)))
    (t b : Fin n → Bool) (scale : ℂ) (z : ZMod (2^n)) :
    let U := MaskPhasePrivate n P Q
    let W := MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D
    let ports := maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U
    let chart := (maskFourierRoute n P Q F).trans (maskFourierSwap n _ _)
    let resources := tensor (NativeBank.basis (fun _ : P => false))
      (cleanInput (A := Q) (gradient n))
    let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
    let shift : ZMod (2^n) := wordResidue (wordValue t)
    let v (a : ZMod (2^n)) : Ket W :=
      maskReverseBodyInput t b (tensor (wordCharacter n scale a) (gradient n))
    (∀ (φ : Ket (MaskPhaseWire n P Q ⊕ (Fin n ⊕ F))) (y : (Fin n ⊕ F) → Bool)
        (ψ : Ket (Fin n)),
        Spectator.slice φ y = embed (tensor ψ (wordCharacter n scale (z+shift))) →
        Spectator.slice (relabel chart.symm (run unmask (relabel chart φ))) y =
          embed (fun x => ψ (x ∘ Sum.inl) * wordCharacter n scale
            (z+shift-wordResidue (wordValue (x ∘ Sum.inl))) (x ∘ Sum.inr))) →
    run (Inverse.compact (parallel (Manuscript.Pair.placeProg ports unmask) ([] : Program D)))
      (v z) = v (z+shift) := by
  dsimp only
  intro act
  let U := MaskPhasePrivate n P Q
  let ports := maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U
  have placement :
      parallel (Manuscript.Pair.placeProg ports unmask) ([] : Program D) =
        Manuscript.Pair.placeProg (ports.trans Function.Embedding.inl) unmask := by
    rw [Manuscript.Pair.parallel_nil_eq,Manuscript.Pair.placeProg_eq,
      Manuscript.Pair.placeProg_eq,Manuscript.Pair.map_rename_rename]
  rw [placement,mask_reverse_body_unmask_chart,mask_reverse_body_unmask_chart,
    mask_place_inverse_tensor]
  rw [mask_unmask_inverse_character unmask _ t scale z act]

end ReverseUnmask

section ReverseEstimator

variable {n s : ℕ} {A R R₁ S₁ R₂ S₂ F U D : Type}

/-- Retained sample word, with its mask and clean sample-private work. -/
def maskReverseSample {R S : Type} (b : Fin n → Bool) (χ : Ket (Fin n)) :
    Ket (MaskSampleSupport n R S) :=
  tensor (tensor (NativeBank.basis b) (NativeBank.basis (fun _ => false)))
    (tensor (NativeBank.basis (fun _ => false)) (tensor χ (NativeBank.basis (fun _ => false))))

/-- Keep the phase and adder work blank while acting on the estimator
core at a fixed additive mask. -/
def maskReverseCorePack (t : Fin n → Bool) :
    Ket (MaskWiredCore n s A R R₁ S₁ R₂ S₂) →ₗ[ℂ]
      Ket (MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D) where
  toFun χ := tensor (tensor (tensor χ (NativeBank.basis t))
    (NativeBank.basis (fun _ => false))) (NativeBank.basis (fun _ => false))
  map_add' χ ξ := by funext w; simp [tensor,add_mul]
  map_smul' c χ := by funext w; simp [tensor,mul_assoc]

private theorem mask_linear_ext_basis {I W : Type} [Fintype I]
    (p q : Ket I →ₗ[ℂ] Ket W) (h : ∀ a, p (NativeBank.basis a) = q (NativeBank.basis a)) :
    p = q := by
  classical
  apply LinearMap.ext
  intro χ
  have expand : χ = ∑ a : I → Bool, χ a • NativeBank.basis a := by
    funext w
    simp [NativeBank.basis,Finset.sum_apply,mul_ite]
  calc
    p χ = p (∑ a : I → Bool, χ a • NativeBank.basis a) := congrArg p expand
    _ = q (∑ a : I → Bool, χ a • NativeBank.basis a) := by simp only [map_sum,map_smul,h]
    _ = q χ := congrArg q expand.symm

/-- At the input of the central estimator inverse, both samples occupy
the actual estimator core, with the quotient and transcript blank. -/
theorem mask_reverse_body_core_chart (t b : Fin n → Bool) (ψ γ : Ket (Fin n)) :
    maskReverseBodyInput (s := s) (A := A) (R := R) (R₁ := R₁) (S₁ := S₁)
        (R₂ := R₂) (S₂ := S₂) (F := F) (U := U) (D := D) t b (tensor ψ γ) =
      maskReverseCorePack t (tensor (NativeBank.basis (fun _ => false))
        (tensor (maskReverseSample b γ) (maskReverseSample b ψ))) := by
  let W := MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ⊕ D
  let f (φ η : Ket (Fin n)) : Ket W := maskReverseBodyInput t b (tensor φ η)
  let g (φ η : Ket (Fin n)) : Ket W :=
    maskReverseCorePack t (tensor (NativeBank.basis (fun _ => false))
      (tensor (maskReverseSample b η) (maskReverseSample b φ)))
  have hb (v a : Fin n → Bool) : f (NativeBank.basis v) (NativeBank.basis a) =
      g (NativeBank.basis v) (NativeBank.basis a) := by
    change maskReverseBodyInput t b (tensor (NativeBank.basis v) (NativeBank.basis a)) = _
    rw [← NativeBank.tensor_basis,mask_reverse_body_basis]
    simp only [g,maskReverseCorePack,LinearMap.coe_mk,AddHom.coe_mk,maskReverseSample,
      ← NativeBank.tensor_basis]
    rfl
  have extendRight (v) : f (NativeBank.basis v) γ = g (NativeBank.basis v) γ := by
    let tf : Ket (Fin n) →ₗ[ℂ] Ket (Words n) :=
      { toFun := tensor (NativeBank.basis v)
        map_add' χ ξ := by funext w; simp [tensor,mul_add]
        map_smul' c χ := by funext w; simp [tensor,mul_left_comm] }
    let rf : Ket (Fin n) →ₗ[ℂ] Ket W := (maskReverseBodyInput t b).comp tf
    let rg : Ket (Fin n) →ₗ[ℂ] Ket W :=
      { toFun := g (NativeBank.basis v)
        map_add' χ ξ := by
          simp only [g]
          rw [← map_add]
          congr 1
          funext w
          simp [maskReverseSample,tensor,mul_add,add_mul]
        map_smul' c χ := by
          simp only [g]
          rw [← map_smul]
          congr 1
          funext w
          simp [maskReverseSample,tensor]
          ring }
    exact congrArg (fun L : Ket (Fin n) →ₗ[ℂ] Ket W => L γ)
      (mask_linear_ext_basis rf rg (hb v))
  let tf : Ket (Fin n) →ₗ[ℂ] Ket (Words n) :=
    { toFun := fun φ => tensor φ γ
      map_add' χ ξ := by funext w; simp [tensor,add_mul]
      map_smul' c χ := by funext w; simp [tensor,mul_assoc] }
  let lf : Ket (Fin n) →ₗ[ℂ] Ket W := (maskReverseBodyInput t b).comp tf
  let lg : Ket (Fin n) →ₗ[ℂ] Ket W :=
    { toFun := fun φ => g φ γ
      map_add' χ ξ := by
        simp only [g]
        rw [← map_add]
        congr 1
        funext w
        simp [maskReverseSample,tensor,mul_add,add_mul]
      map_smul' c χ := by
        simp only [g]
        rw [← map_smul]
        congr 1
        funext w
        simp [maskReverseSample,tensor]
        ring }
  exact congrArg (fun L : Ket (Fin n) →ₗ[ℂ] Ket W => L ψ)
    (mask_linear_ext_basis lf lg extendRight)

private theorem mask_parallel_inverse_tensor {I J : Type} [Fintype I]
    [DecidableEq I] [DecidableEq J] (p : Program I) (χ : Ket I) (σ : Ket J) :
    run (Inverse.compact (parallel p ([] : Program J))) (tensor χ σ) =
      tensor (run (Inverse.compact p) χ) σ := by
  have onto : Function.Surjective (linearRun p) := by
    apply LinearMap.surjective_of_injective
    intro a b eq
    simp only [linearRun_apply] at eq
    simpa only [Inverse.compact_cancel] using congrArg (run (Inverse.compact p)) eq
  obtain ⟨ξ, hξ⟩ := onto χ
  rw [linearRun_apply] at hξ
  rw [← hξ,← run_nil (ψ := σ),← parallel_run,
    Inverse.compact_cancel,Inverse.compact_cancel,run_nil]

/-- Execute the actual central estimator inverse with the additive
mask and both phase-private work registers left in place. -/
theorem mask_reverse_core_compact
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype F] [Fintype U]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq F] [DecidableEq U] [DecidableEq D]
    (middle : Program (MaskWiredCore n s A R R₁ S₁ R₂ S₂))
    (t : Fin n → Bool) (χ : Ket (MaskWiredCore n s A R R₁ S₁ R₂ S₂)) :
    run (Inverse.compact (parallel (parallel (parallel middle ([] : Program (Fin n)))
      ([] : Program (F ⊕ U))) ([] : Program D))) (maskReverseCorePack t χ) =
      maskReverseCorePack t (run (Inverse.compact middle) χ) := by
  change run _ (tensor (tensor (tensor χ (NativeBank.basis t))
    (NativeBank.basis (fun _ => false))) (NativeBank.basis (fun _ => false))) = _
  rw [mask_parallel_inverse_tensor,mask_parallel_inverse_tensor,mask_parallel_inverse_tensor]
  rfl

end ReverseEstimator

section ReversePreparation

variable {n s : ℕ} {A R R₁ S₁ R₂ S₂ P Q U D : Type}

private theorem mask_glue_inl {I W D : Type} (ports : I ↪ W) (x : I → Bool)
    (y : W ⊕ D → Bool) :
    Manuscript.Pair.glue (ports.trans Function.Embedding.inl) x y =
      Sum.elim (Manuscript.Pair.glue ports x (y ∘ Sum.inl)) (y ∘ Sum.inr) := by
  funext j
  rcases j with j|j
  · by_cases inside : j ∈ Set.range ports
    · obtain ⟨i,rfl⟩ := inside
      change Manuscript.Pair.glue (ports.trans Function.Embedding.inl) x y
        ((ports.trans Function.Embedding.inl) i) =
        Manuscript.Pair.glue ports x (y ∘ Sum.inl) (ports i)
      rw [Manuscript.Pair.glue_e,Manuscript.Pair.glue_e]
    · have hnot : Sum.inl j ∉ Set.range (ports.trans (Function.Embedding.inl : W ↪ W ⊕ D)) := by
        rintro ⟨i,hi⟩
        exact inside ⟨i,Sum.inl.inj hi⟩
      rw [Manuscript.Pair.glue_out _ _ _ _ hnot,Sum.elim_inl,Manuscript.Pair.glue_out _ _ _ _ inside]
      rfl
  · rw [Manuscript.Pair.glue_out]
    · rfl
    · rintro ⟨i,hi⟩
      cases hi

private theorem mask_reverse_sample_replace {R S : Type} (b : Fin n → Bool)
    (χ : Ket (Fin n)) (w : MaskSampleSupport n R S → Bool) (x : Fin n → Bool) :
    maskReverseSample b χ (maskSupportCharacterWord w x) =
      maskReverseSample b (fun _ => 1) w * χ x := by
  simp only [maskReverseSample,tensor,Function.comp_def,maskSupportCharacterWord]
  ring

/-- After reversing the estimator, each actual preparation slice has
the same gradient and clean phase work even when its quotient is in
an arbitrary coherent state entangled with the transcript. -/
theorem mask_reverse_prepare_input_slice [Fintype Q]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁] [DecidableEq R₂]
    [DecidableEq S₂] [DecidableEq P] [DecidableEq Q] [DecidableEq U]
    (t b : Fin n → Bool) (ξ : Ket (MaskMiddleWire n s A R)) (v γ : Ket (Fin n))
    (y : MaskRoutedWire n s A R R₁ S₁ R₂ S₂ (MaskPhasePrivate n P Q) U ⊕ D → Bool) :
    let F := MaskPhasePrivate n P Q
    let ports := maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U
    let fullPorts := ports.trans (Function.Embedding.inl :
      MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U ↪ _)
    let e := maskFourierRoute n P Q U
    let φ := maskReverseCorePack t (tensor ξ
      (tensor (maskReverseSample b γ) (maskReverseSample b v)))
    let localInput : Ket (MaskPhaseWire n P Q ⊕ (Fin n ⊕ U)) :=
      fun w => φ (Manuscript.Pair.glue fullPorts (w ∘ e.symm) y)
    let resources := tensor (NativeBank.basis (fun _ : P => false)) (cleanInput (A := Q) γ)
    ∃ χ : Ket (Words n),
      Spectator.slice localInput (y ∘ fullPorts ∘ e ∘ Sum.inr) =
        tensor (cleanInput (A := Fin n) χ) resources := by
  classical
  dsimp only
  let F := MaskPhasePrivate n P Q
  let W := MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U
  let ports := maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U
  let fullPorts := ports.trans (Function.Embedding.inl : W ↪ W ⊕ D)
  let e := maskFourierRoute n P Q U
  let left : W → Bool := y ∘ Sum.inl
  let first : MaskSampleSupport n R₁ S₁ → Bool := fun i => left (.inl (.inl (.inr (.inl i))))
  let second : MaskSampleSupport n R₂ S₂ → Bool := fun i => left (.inl (.inl (.inr (.inr i))))
  let c := maskReverseSample b (fun _ => 1) first * maskReverseSample b (fun _ => 1) second *
    NativeBank.basis t (left ∘ Sum.inl ∘ Sum.inr) *
    NativeBank.basis (fun _ => false) (left ∘ Sum.inr ∘ Sum.inr) *
    NativeBank.basis (fun _ => false) (y ∘ Sum.inr)
  let read (w : Fin n → Bool) (i : MaskMiddleWire n s A R) : Bool :=
    match i with
    | .inl (.inr (.inl j)) => w j
    | i => left (.inl (.inl (.inl i)))
  refine ⟨fun x => ξ (read (x ∘ Sum.inl)) * v (x ∘ Sum.inr) * c,?_⟩
  funext x
  let q := Manuscript.Pair.glue ports
    (Sum.elim x (left ∘ ports ∘ e ∘ Sum.inr) ∘ e.symm) left
  change maskReverseCorePack t (tensor ξ (tensor (maskReverseSample b γ) (maskReverseSample b v)))
      (Manuscript.Pair.glue fullPorts (Sum.elim x (left ∘ ports ∘ e ∘ Sum.inr) ∘ e.symm) y) = _
  rw [mask_glue_inl]
  obtain ⟨hm,hg,hv,ht,hf,hu⟩ := mask_prepare_core_coordinates n s A R R₁ S₁ R₂ S₂ P Q U left x
  have midRead : q ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl = read (x ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) := by
    funext j
    exact hm j
  have firstRead : q ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl =
      maskSupportCharacterWord first (x ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) := by
    funext j
    exact hg j
  have secondRead : q ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr =
      maskSupportCharacterWord second (x ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr) := by
    funext j
    exact hv j
  have addRead : q ∘ Sum.inl ∘ Sum.inr = left ∘ Sum.inl ∘ Sum.inr := funext ht
  have workRead : q ∘ Sum.inr = Sum.elim (fun j : F =>
      match j with
      | .inl i => x (.inl (.inr i))
      | .inr (.inl i) => x (.inr (.inl i))
      | .inr (.inr i) => x (.inr (.inr (.inr i)))) (left ∘ Sum.inr ∘ Sum.inr) := by
    funext j
    cases j with
    | inl j => exact hf j
    | inr j => exact hu j
  change ξ (q ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) *
    (maskReverseSample b γ (q ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl) *
      maskReverseSample b v (q ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr)) *
    NativeBank.basis t (q ∘ Sum.inl ∘ Sum.inr) *
    NativeBank.basis (fun _ => false) (q ∘ Sum.inr) *
    NativeBank.basis (fun _ => false) (y ∘ Sum.inr) =
      cleanInput (A := Fin n) (fun u => ξ (read (u ∘ Sum.inl)) * v (u ∘ Sum.inr) * c) (x ∘ Sum.inl) *
        (NativeBank.basis (fun _ : P => false) (x ∘ Sum.inr ∘ Sum.inl) *
          cleanInput (A := Q) γ (x ∘ Sum.inr ∘ Sum.inr))
  rw [midRead,firstRead,secondRead,addRead,workRead,mask_reverse_sample_replace,mask_reverse_sample_replace]
  have workSplit :
      (fun j : F => match j with
        | .inl i => x (.inl (.inr i))
        | .inr (.inl i) => x (.inr (.inl i))
        | .inr (.inr i) => x (.inr (.inr (.inr i)))) = (fun _ => false) ↔
      (∀ j, x (.inl (.inr j)) = false) ∧ (x ∘ Sum.inr ∘ Sum.inl = fun _ => false) ∧
        (∀ j, x (.inr (.inr (.inr j))) = false) := by
    constructor
    · intro h
      exact ⟨fun j => congrFun h (.inl j),funext (fun j => congrFun h (.inr (.inl j))),
        fun j => congrFun h (.inr (.inr j))⟩
    · rintro ⟨h₁,h₂,h₃⟩
      funext j
      rcases j with j|(j|j)
      · exact h₁ j
      · exact congrFun h₂ j
      · exact h₃ j
  let phase (j : F) := match j with
    | .inl i => x (.inl (.inr i))
    | .inr (.inl i) => x (.inr (.inl i))
    | .inr (.inr i) => x (.inr (.inr (.inr i)))
  have delta : NativeBank.basis (fun _ => false)
      (Sum.elim phase (left ∘ Sum.inr ∘ Sum.inr)) =
      NativeBank.basis (fun _ => false) phase *
        NativeBank.basis (fun _ => false) (left ∘ Sum.inr ∘ Sum.inr) := by
    change NativeBank.basis (fun _ => false) _ = _
    have zeroEq : (fun _ : F ⊕ U => false) = Sum.elim (fun _ => false) (fun _ => false) :=
      funext (fun j => by cases j <;> rfl)
    rw [zeroEq,NativeBank.tensor_basis]
    rfl
  rw [delta]
  change _ = _
  have workSplit' : phase = (fun _ => false) ↔ _ := workSplit
  simp only [c,NativeBank.basis,workSplit',cleanInput,Function.comp_apply]
  by_cases h₁ : ∀ j, x (.inl (.inr j)) = false
  · by_cases h₂ : x ∘ Sum.inr ∘ Sum.inl = fun _ => false
    · by_cases h₃ : ∀ j, x (.inr (.inr (.inr j))) = false
      · rw [if_pos (And.intro h₁ (And.intro h₂ h₃)),if_pos h₁,if_pos h₂,if_pos h₃]
        simp only [Function.comp_def]
        ring
      · simp [h₁,h₂,h₃]
    · simp [h₁,h₂]
  · simp [h₁]

private theorem mask_stage_placed_inverse_slice {I J V W : Type}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (e : I ⊕ J ≃ V)
    (ports : V ↪ W) (p : Program V) (φ : Ket W) (y : W → Bool) :
    let localInput : Ket (I ⊕ J) := fun w =>
      φ (Manuscript.Pair.glue ports (w ∘ e.symm) y)
    run (Inverse.compact (Manuscript.Pair.placeProg ports p)) φ y =
      Spectator.slice (relabel e.symm (run (Inverse.compact p) (relabel e localInput)))
        (y ∘ ports ∘ e ∘ Sum.inr) (y ∘ ports ∘ e ∘ Sum.inl) := by
  dsimp only
  rw [mask_place_inverse_apply]
  have h : relabel e (fun w : I ⊕ J → Bool =>
      φ (Manuscript.Pair.glue ports (w ∘ e.symm) y)) =
      fun w => φ (Manuscript.Pair.glue ports w y) := by
    funext w
    simp [relabel,Function.comp_def]
  rw [h]
  congr 1
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j <;> simp [Spectator.slice,relabel,Function.comp_def]

private theorem mask_sector_of_anchor {C W : Type} (ports : C ↪ W)
    (γ : Ket C) (φ : Ket W) (z : C → Bool) (nonzero : γ z ≠ 0)
    (h : ∀ y, φ y * γ z = γ (y ∘ ports) * φ (Manuscript.Pair.glue ports z y)) :
    MaskCatalystSector ports γ φ := by
  classical
  let e := Manuscript.Pair.placeEquiv ports
  refine ⟨fun w => φ (Sum.elim z w ∘ e.symm) / γ z,?_⟩
  funext y
  simp only [relabel,tensor,Function.comp_def,Manuscript.Pair.placeEquiv_inl,
    Manuscript.Pair.placeEquiv_inr]
  change φ y = γ (y ∘ ports) * (φ (Manuscript.Pair.glue ports z y) / γ z)
  rw [← mul_div_assoc,eq_div_iff nonzero]
  exact h y

/-- Last central inverse. The source preparation's private work is
blank and the retained gradient remains factored on every spectator
slice, including dirty estimator data. -/
theorem mask_reverse_prepare_sector
    [Fintype A] [Fintype R] [Fintype R₁] [Fintype S₁] [Fintype R₂] [Fintype S₂]
    [Fintype P] [Fintype Q] [Fintype U] [Fintype D]
    [DecidableEq A] [DecidableEq R] [DecidableEq R₁] [DecidableEq S₁]
    [DecidableEq R₂] [DecidableEq S₂] [DecidableEq P] [DecidableEq Q]
    [DecidableEq U] [DecidableEq D]
    (prepare : Program (MaskFourierSpine n ⊕ (MaskPhasePrivate n P Q ⊕ U)))
    (t b : Fin n → Bool) (ξ : Ket (MaskMiddleWire n s A R)) (v γ : Ket (Fin n))
    (nonzero : γ (fun _ => false) ≠ 0) :
    let F := MaskPhasePrivate n P Q
    let W := MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U
    let ports := maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U
    let e := maskFourierRoute n P Q U
    let c := maskRoutedCatalystPorts n s A R R₁ S₁ R₂ S₂ F U D
    let g := Function.Embedding.inr.trans c
    let φ : Ket (W ⊕ D) := maskReverseCorePack t (tensor ξ
      (tensor (maskReverseSample b γ) (maskReverseSample b v)))
    let resources := tensor (NativeBank.basis (fun _ : P => false)) (cleanInput (A := Q) γ)
    let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
    (∀ (ϕ : Ket (MaskPhaseWire n P Q ⊕ (Fin n ⊕ U))) (y : (Fin n ⊕ U) → Bool)
        (χ : Ket (Words n)),
        Spectator.slice ϕ y = embed χ →
        ∃ η, Spectator.slice (relabel e.symm
              (run (Inverse.compact prepare) (relabel e ϕ))) y = embed η) →
    MaskCatalystSector g γ
      (run (Inverse.compact (parallel (Manuscript.Pair.placeProg ports prepare) ([] : Program D))) φ) := by
  classical
  dsimp only
  intro act
  let F := MaskPhasePrivate n P Q
  let W := MaskRoutedWire n s A R R₁ S₁ R₂ S₂ F U
  let ports := maskEstimatorSpine n s A R R₁ S₁ R₂ S₂ F U
  let fullPorts := ports.trans (Function.Embedding.inl : W ↪ W ⊕ D)
  let e := maskFourierRoute n P Q U
  let c := maskRoutedCatalystPorts n s A R R₁ S₁ R₂ S₂ F U D
  let g := Function.Embedding.inr.trans c
  let φ : Ket (W ⊕ D) := maskReverseCorePack t (tensor ξ
    (tensor (maskReverseSample b γ) (maskReverseSample b v)))
  let resources := tensor (NativeBank.basis (fun _ : P => false)) (cleanInput (A := Q) γ)
  let embed (χ : Ket (Words n)) := tensor (cleanInput (A := Fin n) χ) resources
  have placement : parallel (Manuscript.Pair.placeProg ports prepare) ([] : Program D) =
      Manuscript.Pair.placeProg fullPorts prepare := by
    rw [Manuscript.Pair.parallel_nil_eq,Manuscript.Pair.placeProg_eq,
      Manuscript.Pair.placeProg_eq,Manuscript.Pair.map_rename_rename]
  change MaskCatalystSector g γ
      (run (Inverse.compact (parallel (Manuscript.Pair.placeProg ports prepare) ([] : Program D))) φ)
  rw [placement]
  apply mask_sector_of_anchor g γ _ (fun _ => false) nonzero
  intro y
  let y₀ := Manuscript.Pair.glue g (fun _ => false) y
  let loc (w : W ⊕ D → Bool) : Ket (MaskPhaseWire n P Q ⊕ (Fin n ⊕ U)) :=
    fun a => φ (Manuscript.Pair.glue fullPorts (a ∘ e.symm) w)
  let ws (w : W ⊕ D → Bool) := w ∘ fullPorts ∘ e ∘ Sum.inr
  let wi (w : W ⊕ D → Bool) := w ∘ fullPorts ∘ e ∘ Sum.inl
  have measure (w : W ⊕ D → Bool) :
      run (Inverse.compact (Manuscript.Pair.placeProg fullPorts prepare)) φ w =
      Spectator.slice (relabel e.symm (run (Inverse.compact prepare) (relabel e (loc w))))
        (ws w) (wi w) := mask_stage_placed_inverse_slice e fullPorts prepare φ w
  have loc_eq : loc y₀ = loc y := by
    funext a
    change φ (Manuscript.Pair.glue fullPorts (a ∘ e.symm) y₀) =
      φ (Manuscript.Pair.glue fullPorts (a ∘ e.symm) y)
    apply congrArg φ
    funext j
    by_cases hj : j ∈ Set.range fullPorts
    · obtain ⟨i,rfl⟩ := hj
      rw [Manuscript.Pair.glue_e,Manuscript.Pair.glue_e]
    · rw [Manuscript.Pair.glue_out _ _ _ _ hj,Manuscript.Pair.glue_out _ _ _ _ hj]
      apply Manuscript.Pair.glue_out
      rintro ⟨i,hi⟩
      exact hj ⟨e (.inl (.inr (.inr (.inl i)))),hi⟩
  have ws_eq : ws y₀ = ws y := by
    funext j
    apply Manuscript.Pair.glue_out
    rintro ⟨i,hi⟩
    have contra := e.injective (fullPorts.injective
      (show fullPorts (e (.inl (.inr (.inr (.inl i))))) = fullPorts (e (.inr j)) from hi))
    cases contra
  have untouched (j : MaskPhaseWire n P Q)
      (hj : ∀ i : Fin n, j ≠ .inr (.inr (.inl i))) : wi y₀ j = wi y j := by
    apply Manuscript.Pair.glue_out
    rintro ⟨i,hi⟩
    have eq := e.injective (fullPorts.injective
      (show fullPorts (e (.inl (.inr (.inr (.inl i))))) = fullPorts (e (.inl j)) from hi))
    exact hj i (Sum.inl.inj eq).symm
  obtain ⟨χ,hχ⟩ := mask_reverse_prepare_input_slice t b ξ v γ y
  obtain ⟨η,hη⟩ := act (loc y) (ws y) χ hχ
  change _ * γ (fun _ => false) = γ (y ∘ g) *
    run (Inverse.compact (Manuscript.Pair.placeProg fullPorts prepare)) φ y₀
  rw [measure y,measure y₀,loc_eq,ws_eq,hη]
  change embed η (wi y) * γ (fun _ => false) = γ (y ∘ g) * embed η (wi y₀)
  have readData : wi y₀ ∘ Sum.inl = wi y ∘ Sum.inl :=
    funext (fun j => untouched (.inl j) (by intro i h; cases h))
  have readP : wi y₀ ∘ Sum.inr ∘ Sum.inl = wi y ∘ Sum.inr ∘ Sum.inl :=
    funext (fun j => untouched (.inr (.inl j)) (by intro i h; cases h))
  have readQ (j : Q) : wi y₀ (.inr (.inr (.inr j))) = wi y (.inr (.inr (.inr j))) :=
    untouched _ (by intro i h; cases h)
  have readG : wi y₀ ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl = (fun _ => false) := by
    funext j
    exact Manuscript.Pair.glue_e g _ y j
  have readG' : wi y ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl = y ∘ g := rfl
  change cleanInput (A := Fin n) η (wi y ∘ Sum.inl) *
      (NativeBank.basis (fun _ : P => false) (wi y ∘ Sum.inr ∘ Sum.inl) *
        cleanInput (A := Q) γ (wi y ∘ Sum.inr ∘ Sum.inr)) * γ (fun _ => false) =
    γ (y ∘ g) * (cleanInput (A := Fin n) η (wi y₀ ∘ Sum.inl) *
      (NativeBank.basis (fun _ : P => false) (wi y₀ ∘ Sum.inr ∘ Sum.inl) *
        cleanInput (A := Q) γ (wi y₀ ∘ Sum.inr ∘ Sum.inr)))
  rw [readData,readP]
  simp only [cleanInput,Function.comp_apply,readQ]
  by_cases h : ∀ j : Q, wi y (.inr (.inr (.inr j))) = false
  · rw [if_pos h,if_pos h]
    change _ * (_ * γ (wi y ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)) * _ =
      _ * (_ * (_ * γ (wi y₀ ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)))
    rw [readG,readG']
    ring
  · rw [if_neg h,if_neg h]
    ring

end ReversePreparation

end

end DepthReduction.Exact.CatalyticQFT

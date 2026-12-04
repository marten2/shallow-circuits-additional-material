module

public import DepthReduction.PairingSemantics
public import DepthReduction.BankLocality
public import DepthReduction.TerminalChain

/-! # Ordered data frame of a recorded pairing pass

An ordered word retains every Pauli sign. Hadamards conjugate its individual
letters. Its bit shift is the parity of the X letters at each wire.
-/

@[expose] public section

namespace DepthReduction.Pairing.Branch
open Circuit Bank SiteCompiler Slots

variable {W : Type} [DecidableEq W]

structure Letter (W : Type) where
  wire : W
  isX : Bool
  enabled : Bool

def toggle (w : W) (b : Bool) (x : W → Bool) := Function.update x w (xor (x w) b)

noncomputable def Letter.act (l : Letter W) (ψ : Ket W) (y : W → Bool) : ℂ :=
  if l.isX then ψ (toggle l.wire l.enabled y) else phase (l.enabled && y l.wire) * ψ y

noncomputable def action (ls : List (Letter W)) (ψ : Ket W) := ls.foldr Letter.act ψ

def shifted (ls : List (Letter W)) (y : W → Bool) := ls.foldl
  (fun x l => if l.isX then toggle l.wire l.enabled x else x) y

noncomputable def diagonal (f : (W → Bool) → ℂ) (ψ : Ket W) := fun y => f y * ψ y

theorem slide (ls : List (Letter W)) (f : (W → Bool) → ℂ) (ψ : Ket W) (y : W → Bool) :
    action ls (diagonal f ψ) y = f (shifted ls y) * action ls ψ y := by
  induction ls generalizing y with
  | nil => rfl
  | cons l ls ih =>
    by_cases hx : l.isX
    · exact (by simpa [action,Letter.act,hx,shifted] using ih (toggle l.wire l.enabled y))
    · simp only [action,List.foldr_cons,Letter.act,ite_eq_right hx,shifted,List.foldl_cons]
      rw [show ls.foldr Letter.act (diagonal f ψ) y = _ from ih y]; dsimp only [shifted,action]; ring

theorem action_smul (ls : List (Letter W)) (c : ℂ) (ψ : Ket W) :
    action ls (c • ψ) = c • action ls ψ := by
  funext y
  exact slide ls (fun _ => c) ψ y

def afterCut (cut : W → Bool) (l : Letter W) : Letter W := {l with isX := xor l.isX (cut l.wire)}

private theorem toggle_id (l : W) (x : W → Bool) : toggle l false x = x := by simp [toggle]

private theorem H_cross (a : W) (l : Letter W) (ψ : Ket W) :
    (Gate.H a).act (l.act ψ) = (afterCut (· == a) l).act ((Gate.H a).act ψ) := by
  obtain ⟨w,b,c⟩ := l
  funext y
  by_cases hw : w = a
  · subst w
    cases c <;> cases b <;> cases ha : y a <;>
      simp [Letter.act,afterCut,Gate.act,toggle,Slots.H,ha,Function.update_idem,Slots.phase] <;> ring_nf; simp
  · cases b
    · simp [Letter.act,afterCut,hw,Gate.act,Slots.H]; ring
    · simp [Letter.act,afterCut,hw,Gate.act,toggle,Function.update_of_ne (Ne.symm hw),Function.update_comm hw]

private theorem cross_word (a : W) (ls : List (Letter W)) (ψ : Ket W) :
    (Gate.H a).act (action ls ψ) = action (ls.map (afterCut (· == a))) ((Gate.H a).act ψ) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change (Gate.H a).act (l.act (action ls ψ)) = _
    rw [H_cross,ih]; rfl

private theorem cross_all (ws : List W) (nd : ws.Nodup) (ls : List (Letter W)) (ψ : Ket W) :
    sweep (ws.map Gate.H) (action ls ψ) = action (ls.map (afterCut (ws.contains ·))) (sweep (ws.map Gate.H) ψ) := by
  induction ws generalizing ls ψ with
  | nil =>
    have idl : afterCut (W := W) (fun _ => false) = id := by funext l; simp [afterCut]
    simp [idl]
  | cons a ws ih =>
    rw [List.map_cons,sweep_cons,cross_word,ih nd.of_cons,sweep_cons,List.map_map]
    congr 1
    apply List.map_congr_left
    intro l _
    by_cases h : l.wire = a
    · simp [afterCut,h,(List.nodup_cons.mp nd).1]
    · simp [afterCut,h,beq_eq_false_iff_ne.mpr h]

theorem boundary_transport [Fintype W] (cut : W → Bool) (ls : List (Letter W)) (ψ : Ket W) :
    run [TerminalChain.boundary cut] (action ls ψ) =
      action (ls.map (afterCut cut)) (run [TerminalChain.boundary cut] ψ) := by
  simp only [run_singleton,TerminalChain.boundary]; rw [cross_all _ (Finset.nodup_toList _)]
  congr 1
  apply List.map_congr_left
  intro l _
  simp [afterCut]

/-- Data-side branch of a site at a fixed fine-grained transcript. -/
structure Site (W : Type) where
  axes : List W
  record : Fin axes.length → Bool
  scalar : ℂ
  sample : (W → Bool) → ℂ
  exact : ∀ y, sample y = scalar * (∏ i, Slots.phase (record i && y (axes.get i))) * Slots.phase (axes.all y)

def Site.letters (s : Site W) : List (Letter W) :=
  (List.finRange s.axes.length).map fun i => ⟨s.axes.get i,false,s.record i⟩

private theorem zword (ps : List (W × Bool)) (ψ : Ket W) (y : W → Bool) :
    action (ps.map fun p => ⟨p.1,false,p.2⟩) ψ y =
      (ps.map (fun p => phase (p.2 && y p.1))).prod * ψ y := by
  induction ps with
  | nil => simp [action]
  | cons p ps ih =>
    change phase (p.2 && y p.1) * action _ ψ y = _
    simp [ih,mul_assoc]

theorem Site.letters_act (s : Site W) (ψ : Ket W) (y : W → Bool) :
    action s.letters ψ y = (∏ i, phase (s.record i && y (s.axes.get i))) * ψ y := by
  have h := zword ((List.finRange s.axes.length).map (fun i => (s.axes.get i,s.record i))) ψ y
  simpa only [Site.letters,←List.prod_ofFn,List.ofFn_eq_map,List.map_map,Function.comp_def] using h

theorem append_action (as bs : List (Letter W)) (ψ : Ket W) :
    action (as++bs) ψ = action as (action bs ψ) := List.foldr_append ..

noncomputable def siteRead (s : Site W) (incoming : W → Bool) (ψ : Ket W) :=
  diagonal (fun y => s.sample fun i => xor (y i) (incoming i)) ψ

def shiftMask (ls : List (Letter W)) := shifted ls (fun _ => false)

private theorem toggle_at (w i : W) (b : Bool) (y : W → Bool) :
    toggle w b y i = xor (y i) ((w == i) && b) := by
  by_cases h : i = w
  · simp [h,toggle]
  · simp [toggle,Function.update_of_ne h,beq_eq_false_iff_ne.mpr (Ne.symm h)]

theorem shifted_xor (ls : List (Letter W)) (y f : W → Bool) :
    shifted ls (fun i => xor (y i) (f i)) = fun i => xor (shifted ls y i) (f i) := by
  induction ls generalizing y with
  | nil => rfl
  | cons l ls ih =>
    by_cases h : l.isX
    · change shifted ls (if l.isX then _ else _) = _
      simp only [h,ite_true]
      have eq : toggle l.wire l.enabled (fun i => xor (y i) (f i)) =
          fun i => xor (toggle l.wire l.enabled y i) (f i) := by
        funext i; simp only [toggle_at,Bool.xor_right_comm]
      rw [eq,ih]; simp [shifted,h]
    · simpa [shifted,h] using ih y

theorem shifted_eq (ls : List (Letter W)) (y : W → Bool) : shifted ls y = fun i => xor (y i) (shiftMask ls i) := by
  simpa [shiftMask,Bool.xor_comm] using shifted_xor ls (fun _ => false) y

theorem Site.branch_on_frame (s : Site W) (ls : List (Letter W)) (ψ : Ket W) :
    siteRead s (shiftMask ls) (action ls ψ) =
      s.scalar • action (ls++s.letters) (diagonal (fun x => phase (s.axes.all x)) ψ) := by
  have e : action s.letters (diagonal (fun x => phase (s.axes.all x)) ψ) =
      diagonal (fun y => (∏ i, phase (s.record i && y (s.axes.get i))) * phase (s.axes.all y)) ψ := by
    funext y; rw [s.letters_act]; simp [diagonal,mul_assoc]
  funext y; rw [append_action,e]
  change s.sample _ * action ls ψ y = s.scalar * action ls (diagonal _ _) y
  rw [slide,shifted_eq,s.exact]; ring

/-- Process all sites at one clock tick. Their frames are Z letters, so the
same incoming X mask applies throughout the bank. -/
noncomputable def readBank (ss : List (Site W)) (incoming : W → Bool) (ψ : Ket W) :=
  ss.foldl (fun state s => siteRead s incoming state) ψ

private theorem z_shift (ss : List (Letter W)) (zero : ∀ l ∈ ss, l.isX = false) (y : W → Bool) :
    shifted ss y = y := by
  induction ss with
  | nil => rfl
  | cons l ss ih =>
    simpa [shifted,zero l (by simp)] using ih (fun t ht => zero t (by simp [ht]))

theorem Site.shift_letters (s : Site W) (ls : List (Letter W)) : shiftMask (ls++s.letters) = shiftMask ls := by
  change (ls++s.letters).foldl _ _ = _
  rw [List.foldl_append]
  apply z_shift
  rintro l hl
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  rfl

omit [DecidableEq W] in
theorem readBank_smul (ss : List (Site W)) (m : W → Bool) (t : ℂ) (ψ : Ket W) :
    readBank ss m (t • ψ) = t • readBank ss m ψ := by
  induction ss generalizing ψ with
  | nil => rfl
  | cons a ss ih =>
    change readBank ss m (siteRead a m (t • ψ)) = _
    rw [show siteRead a m (t • ψ) = t • siteRead a m ψ by funext y; change _ * (t * _) = t * (_ * _); ring]
    exact ih _

theorem bank_exact (ss : List (Site W)) (ls : List (Letter W)) (ψ : Ket W) :
    readBank ss (shiftMask ls) (action ls ψ) =
      (ss.map Site.scalar).prod • action (ls++ss.flatMap Site.letters)
        (NativeBank.action (ss.map Site.axes) ψ) := by
  induction ss generalizing ls ψ with
  | nil =>
    simpa only [readBank,List.foldl_nil,List.map_nil,List.prod_nil,List.flatMap_nil,List.append_nil,one_smul] using
      congrArg (action ls) (show ψ = NativeBank.action ([] : Poly W) ψ by funext x; simp [NativeBank.action,eval,Slots.phase])
  | cons s ss ih =>
    change readBank ss (shiftMask ls) (siteRead s (shiftMask ls) (action ls ψ)) = _
    rw [s.branch_on_frame,← s.shift_letters ls]
    rw [readBank_smul,ih,smul_smul]
    simp only [List.flatMap_cons,List.map_cons,List.prod_cons,List.append_assoc]
    congr 2
    funext y
    change phase (eval (ss.map Site.axes) y) * (phase (s.axes.all y) * ψ y) =
      phase (xor (s.axes.all y) (eval (ss.map Site.axes) y)) * ψ y
    generalize (s.axes.all y) = a, eval (ss.map Site.axes) y = b
    cases a <;> cases b <;> simp [phase]

noncomputable def leftOverlap (v : Wire → Bool) : (k : ℕ) → Left Wire k → ℂ
  | 0, _ => 1
  | k+1, r => transcriptOverlap (k+1) k (fun m => r.oneHotBra (maskPositions _ m.val) v)

noncomputable def leftSample (v : Wire → Bool) : (bs : List Bool) → Left Wire bs.length → ℂ
  | [], _ => -1
  | b::bs, r =>
    (∏ i : Fin (bs.length+1), phase ((b::bs).get i && xor (v (r.z i)) (v (r.exit i)))) *
      contractedSite (b::bs) bs.length (fun m => r.oneHotBra (maskPositions _ m.val) v)

theorem leftSample_spec (v : Wire → Bool) (bs : List Bool) (r : Left Wire bs.length) :
    leftSample v bs r = leftOverlap v bs.length r *
      (∏ i, phase (eval (r.corrected i) v && bs.get i)) * phase (bs.all id) := by
  cases bs with
  | nil => simp [leftSample,leftOverlap,phase]
  | cons b bs =>
    rw [show leftSample v (b::bs) r = _ from Left.site_branch b bs r v]
    simp only [leftOverlap,List.length_cons,Bool.and_comm]
    ac_rfl

noncomputable def rightOverlap (v : Wire → Bool) : (k : ℕ) → Right Wire k → ℂ
  | 0, _ => 1
  | k+1, r => transcriptOverlap (k+1) k (fun m => r.oneHotBra (maskPositions _ m.val) v)

noncomputable def rightSample (v : Wire → Bool) : (bs : List Bool) → Right Wire bs.length → ℂ
  | [], _ => -1
  | b::bs, r =>
    (∏ i : Fin (bs.length+1), phase ((b::bs).get i && xor (v (r.z i)) (v (r.exit i)))) *
      contractedSite (b::bs) bs.length (fun m => r.oneHotBra (maskPositions _ m.val) v)

theorem rightSample_spec (v : Wire → Bool) (bs : List Bool) (r : Right Wire bs.length) :
    rightSample v bs r = rightOverlap v bs.length r *
      (∏ i, phase (eval (r.corrected i) v && bs.get i)) * phase (bs.all id) := by
  cases bs with
  | nil => simp [rightSample,rightOverlap,phase]
  | cons b bs =>
    rw [show rightSample v (b::bs) r = _ from Right.site_branch b bs r v]
    simp only [rightOverlap,List.length_cons,Bool.and_comm]
    ac_rfl

noncomputable def geometricSite (F : ℕ → Type) (read : ∀ {k}, F k → Fin k → Bool)
    (overlap : ∀ k, F k → ℂ) (sample : ∀ bs : List Bool, F bs.length → ℂ)
    (spec : ∀ bs r, sample bs r = overlap bs.length r * (∏ i, phase (read r i && bs.get i)) * phase (bs.all id))
    (s : OldSite W) (r : F s.axes.length) : Site W where
  axes := s.axes
  record i := read r i
  scalar := overlap s.axes.length r
  sample y := sample (s.axes.map y) ((List.length_map (f := y)).symm ▸ r)
  exact y := by
    let bs := s.axes.map y
    have size : bs.length = s.axes.length := List.length_map y
    have cast_spec (r' : F bs.length) (h : size ▸ r' = r) :
        overlap bs.length r' = overlap s.axes.length r ∧
          (∀ i : Fin bs.length, read r' i = read r (Fin.cast size i)) := by
      subst r
      generalize s.axes.length = n at size ⊢
      subst n
      exact ⟨rfl,fun _ => rfl⟩
    let r' : F bs.length := size.symm ▸ r
    obtain ⟨cs,cr⟩ := cast_spec r' (by apply eq_of_heq; exact (eqRec_heq ..).trans (eqRec_heq ..))
    change sample bs r' = _
    rw [spec,cs]
    congr 2
    · rw [← Equiv.prod_comp (finCongr size) (fun i => phase (read r i && y (s.axes.get i)))]
      apply Finset.prod_congr rfl
      intro i _
      rw [cr]; simp [bs,List.get_eq_getElem]
    · simp [bs,List.all_map]

noncomputable def leftSite (s : OldSite W) (r : Left Wire s.axes.length) (v : Wire → Bool) :=
  geometricSite (Left Wire) (fun t i => eval (t.corrected i) v) (leftOverlap v) (leftSample v)
    (leftSample_spec v) s r

noncomputable def rightSite (s : OldSite W) (r : Right Wire s.axes.length) (v : Wire → Bool) :=
  geometricSite (Right Wire) (fun t i => eval (t.corrected i) v) (rightOverlap v) (rightSample v)
    (rightSample_spec v) s r

def nextFrame (cut : W → Bool) (ls : List (Letter W)) (ss : List (Site W)) :=
  (ls++ss.flatMap Site.letters).map (afterCut cut)

noncomputable def idealSteps [Fintype W] (cut : ℕ → W → Bool) (j : ℕ) :
    List (List (Site W)) → List (TerminalChain.Step W)
  | [] => []
  | ss::rest => ⟨ss.map Site.axes,TerminalChain.boundary (cut (j+1))⟩ :: idealSteps cut (j+1) rest

noncomputable def readChain [Fintype W] (cut : ℕ → W → Bool) (j : ℕ) (ls : List (Letter W)) :
    List (List (Site W)) → Ket W → Ket W
  | [], ψ => ψ
  | ss::rest, ψ => readChain cut (j+1) (nextFrame (cut (j+1)) ls ss) rest
      (run [TerminalChain.boundary (cut (j+1))] (readBank ss (shiftMask ls) ψ))

def finalFrame (cut : ℕ → W → Bool) (j : ℕ) (ls : List (Letter W)) :
    List (List (Site W)) → List (Letter W)
  | [] => ls
  | ss::rest => finalFrame cut (j+1) (nextFrame (cut (j+1)) ls ss) rest

def scalar (ss : List (List (Site W))) := (ss.map (fun bank => (bank.map Site.scalar).prod)).prod

private theorem Hs_smul [Fintype W] (cut : W → Bool) (t : ℂ) (ψ : Ket W) :
    run [TerminalChain.boundary cut] (t • ψ) = t • run [TerminalChain.boundary cut] ψ := by
  rw [← linearRun_apply,map_smul,linearRun_apply]

theorem readChain_smul [Fintype W] (cut : ℕ → W → Bool) (j : ℕ) (ls : List (Letter W))
    (ss : List (List (Site W))) (t : ℂ) (ψ : Ket W) :
    readChain cut j ls ss (t • ψ) = t • readChain cut j ls ss ψ := by
  induction ss generalizing j ls ψ with
  | nil => rfl
  | cons s ss ih => simp only [readChain,readBank_smul,Hs_smul,ih]

/-- The complete ordered data branch agrees with the old chain on every
amplitude function, up to its terminal Pauli word and transcript scalar. -/
theorem chain_exact [Fintype W] (cut : ℕ → W → Bool) (j : ℕ) (ls : List (Letter W))
    (ss : List (List (Site W))) (ψ : Ket W) :
    readChain cut j ls ss (action ls ψ) = scalar ss • action (finalFrame cut j ls ss)
      (TerminalChain.execute (idealSteps cut j ss) ψ) := by
  induction ss generalizing j ls ψ with
  | nil => simp [readChain,scalar,finalFrame,idealSteps,TerminalChain.execute]
  | cons s ss ih =>
    simp only [readChain,bank_exact,Hs_smul,boundary_transport,readChain_smul,finalFrame]
    rw [show ((ls++s.flatMap Site.letters).map (afterCut (cut (j+1)))) = nextFrame (cut (j+1)) ls s from rfl,ih]
    simp only [scalar,List.map_cons,List.prod_cons,smul_smul]
    rfl

def mark (want : Bool) (w : W) (l : Letter W) := (l.wire == w) && (l.isX == want) && l.enabled
def mask (want : Bool) (ls : List (Letter W)) (w : W) := Junction.parity (ls.map (mark want w))

private theorem par_append (xs ys : List Bool) :
    Junction.parity (xs++ys) = xor (Junction.parity xs) (Junction.parity ys) := by
  induction xs with
  | nil => simp [Junction.parity]
  | cons b xs ih => simpa [Junction.parity,Bool.xor_assoc] using congrArg (xor b) ih

private theorem shift_apply (ls : List (Letter W)) (y : W → Bool) (w : W) :
    shifted ls y w = xor (y w) (mask true ls w) := by
  induction ls generalizing y with
  | nil => simp [shifted,mask,Junction.parity]
  | cons l ls ih =>
    change shifted ls (if l.isX then toggle l.wire l.enabled y else y) w = _
    rw [ih]
    cases b : l.isX <;> simp [mark,mask,Junction.parity,b,toggle_at]

theorem shiftMask_eq (ls : List (Letter W)) (w : W) : shiftMask ls w = mask true ls w := by
  simp [shiftMask,shift_apply]

private theorem mask_cut (cut : W → Bool) (ls : List (Letter W)) (want : Bool) (w : W) :
    mask want (ls.map (afterCut cut)) w = mask (xor want (cut w)) ls w := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change xor (mark want w _) (mask want (ls.map _) w) = xor (mark _ w l) (mask _ ls w)
    rw [ih]; congr 1
    by_cases h : l.wire = w
    · cases e : cut w <;> cases b : l.isX <;> cases want <;> simp [mark,afterCut,h,e,b]
    · simp [mark,afterCut,beq_eq_false_iff_ne.mpr h]

def collected (ss : List (Site W)) (w : W) := mask false (ss.flatMap Site.letters) w

private theorem readout_mask (ss : List (Site W)) (w : W) : mask true (ss.flatMap Site.letters) w = false := by
  unfold mask
  have hz (l : Letter W) (hl : l ∈ ss.flatMap Site.letters) : mark true w l = false := by
    obtain ⟨s,_,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp [mark]
  have all (xs : List (Letter W)) (h : ∀ l ∈ xs, mark true w l = false) : Junction.parity (xs.map (mark true w)) = false := by
    induction xs with
    | nil => rfl
    | cons l ls ih => simpa [Junction.parity,h] using ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
  exact all _ hz

theorem mask_step (cut : W → Bool) (ls : List (Letter W)) (ss : List (Site W)) (w : W) (want : Bool) :
    mask want (nextFrame cut ls ss) w =
      let ask := xor want (cut w)
      xor (mask ask ls w) (if ask then false else collected ss w) := by
  rw [nextFrame,mask_cut]
  change Junction.parity ((ls++ss.flatMap Site.letters).map _) = _
  rw [List.map_append,par_append]
  cases hx : xor want (cut w)
  · rfl
  · change xor (mask true ls w) (mask true (ss.flatMap Site.letters) w) = _; rw [readout_mask]; simp

def priorFrame (ss : List (List (Site W))) (cut : ℕ → W → Bool) : ℕ → List (Letter W)
  | 0 => []
  | j+1 => nextFrame (cut (j+1)) (priorFrame ss cut j) (ss[j]?.getD [])

private theorem collected_off (ss : List (Site W)) (w : W) (h : ∀ s ∈ ss, w ∉ s.axes) : collected ss w = false := by
  let ls := ss.flatMap Site.letters
  have hn (l : Letter W) (hl : l ∈ ls) : l.wire ≠ w := by
    obtain ⟨s,hs,h'⟩ := List.mem_flatMap.mp hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h'
    intro eq; exact h s hs (eq ▸ List.get_mem s.axes i)
  have aux (xs : List (Letter W)) (h : ∀ l ∈ xs, l.wire ≠ w) : mask false xs w = false := by
    induction xs with
    | nil => rfl
    | cons l xs ih =>
      change xor (mark false w l) (mask false xs w) = false
      rw [ih (fun t ht => h t (by simp [ht]))]
      simp [mark,beq_eq_false_iff_ne.mpr (h l (by simp))]
  exact aux ls hn

private theorem prefix_empty (ss : List (List (Site W))) (cut : ℕ → W → Bool) (j : ℕ) (w : W)
    (off : ∀ i < j, ∀ s ∈ ss[i]?.getD [], w ∉ s.axes) (want : Bool) :
    mask want (priorFrame ss cut j) w = false := by
  induction j generalizing want with
  | zero => rfl
  | succ j ih =>
    rw [priorFrame,mask_step]; dsimp only; rw [ih (fun i hi => off i (by omega)),collected_off _ _ (off j (by omega))]
    simp

private theorem prefix_unswitched (ss : List (List (Site W))) (cut : ℕ → W → Bool) (j : ℕ) (w : W)
    (stationary : ∀ b, 0 < b → b ≤ j → cut b w = false) :
    mask true (priorFrame ss cut j) w = false := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [priorFrame,mask_step,stationary _ (by omega) (by omega)]
    simpa using ih (fun b hb le => stationary b hb (by omega))

omit [DecidableEq W] in
private theorem scope (ss : List (List (Site W))) (cut : ℕ → W → Bool)
    (h : CutLocal (ss.map (List.map Site.axes)) cut) (j : ℕ) (s : Site W)
    (hs : s ∈ ss[j]?.getD []) (w : W) (hw : w ∈ s.axes) (b : ℕ) (hb : cut b w) : b = j ∨ b = j+1 := by
  cases eq : ss[j]? with
  | none => simp [eq] at hs
  | some ts =>
    have src : (ss.map (List.map Site.axes))[j]? = some (ts.map Site.axes) := by simp [eq]
    exact h _ _ src _ (List.mem_map.mpr ⟨s,by simpa [eq] using hs,rfl⟩) w hw b hb

/-- On a read at clock j, the X component of the entire ordered history
depends only on corrected occurrences of that wire one bank earlier, and
only across a Hadamard. The entrance frame is empty. -/
theorem prefix_adjacent (ss : List (List (Site W))) (cut : ℕ → W → Bool)
    (locality : CutLocal (ss.map (List.map Site.axes)) cut) (j : ℕ)
    (s : Site W) (hs : s ∈ ss[j]?.getD []) (w : W) (hw : w ∈ s.axes) :
    shiftMask (priorFrame ss cut j) w =
      (match j with
      | 0 => false
      | k+1 => cut (k+1) w && collected (ss[k]?.getD []) w) := by
  rw [shiftMask_eq]
  cases j with
  | zero => rfl
  | succ j =>
    by_cases crossed : cut (j+1) w
    · rw [priorFrame,mask_step,crossed]
      have fresh : ∀ i < j, ∀ a ∈ ss[i]?.getD [], w ∉ a.axes := by
        intro i hi a ha hit
        have near := scope ss cut locality i a ha w hit (j+1) crossed
        omega
      simp [prefix_empty ss cut j w fresh,crossed]
    · apply (prefix_unswitched ss cut (j+1) w ?_).trans
      · simp [crossed]
      · intro b _ hb
        by_contra! on
        have near := scope ss cut locality _ s hs w hw b (Bool.eq_true_of_not_eq_false on)
        obtain rfl|rfl := near <;> simp_all

def adjacentMask (ss : List (List (Site W))) (cut : ℕ → W → Bool) : ℕ → W → Bool
  | 0, _ => false
  | j+1,w => cut (j+1) w && collected (ss[j]?.getD []) w

omit [DecidableEq W] in
private theorem same_sample (s : Site W) (x z : W → Bool) (eq : ∀ w ∈ s.axes, x w = z w) :
    s.sample x = s.sample z := by
  rw [s.exact,s.exact]
  have h : s.axes.map x = s.axes.map z := List.map_inj_left.mpr eq
  have all : s.axes.all x = s.axes.all z := by
    simpa only [List.all_map,Function.comp_def,id_eq] using congrArg (List.all · id) h
  rw [all]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  rw [eq _ (List.get_mem _ i)]

omit [DecidableEq W] in
private theorem readBank_congr (ss : List (Site W)) (f g : W → Bool)
    (h : ∀ s ∈ ss, ∀ w ∈ s.axes, f w = g w) (ψ : Ket W) : readBank ss f ψ = readBank ss g ψ := by
  induction ss generalizing ψ with
  | nil => rfl
  | cons s ss ih =>
    have eq : siteRead s f ψ = siteRead s g ψ := by
      funext y
      apply congrArg (· * ψ y)
      exact same_sample s _ _ (fun w hw => congrArg (xor (y w)) (h s (by simp) w hw))
    change readBank ss f (siteRead s f ψ) = _
    rw [eq,ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    rfl

noncomputable def readAt [Fintype W] (cut incoming : ℕ → W → Bool) (j : ℕ) :
    List (List (Site W)) → Ket W → Ket W
  | [], ψ => ψ
  | ss::rest, ψ => readAt cut incoming (j+1) rest
      (run [TerminalChain.boundary (cut (j+1))] (readBank ss (incoming j) ψ))

private theorem adjacent_chain [Fintype W] (ss : List (List (Site W))) (cut : ℕ → W → Bool)
    (locality : CutLocal (ss.map (List.map Site.axes)) cut) (todo : List (List (Site W))) (j : ℕ)
    (aligned : ∀ i : ℕ, ss[j+i]? = todo[i]?) (ψ : Ket W) :
    readAt cut (adjacentMask ss cut) j todo ψ = readChain cut j (priorFrame ss cut j) todo ψ := by
  induction todo generalizing j ψ with
  | nil => rfl
  | cons a todo ih =>
    have head : ss[j]? = some a := by simpa using aligned 0
    have same : readBank a (adjacentMask ss cut j) ψ = readBank a (shiftMask (priorFrame ss cut j)) ψ := by
      apply readBank_congr
      intro s hs w hw
      have e := (prefix_adjacent ss cut locality j s (by simpa [head] using hs) w hw).symm
      cases j <;> exact e
    simp only [readAt,readChain,same]
    rw [ih (j+1) (fun i => by simpa [Nat.add_assoc,Nat.add_comm 1] using aligned (i+1))]
    simp [priorFrame,head]

/-- Every data-side offset used by this chain is computed solely from the
preceding source bank and the current cut. -/
theorem local_chain_exact [Fintype W] (ss : List (List (Site W))) (cut : ℕ → W → Bool)
    (locality : CutLocal (ss.map (List.map Site.axes)) cut) (ψ : Ket W) :
    readAt cut (adjacentMask ss cut) 0 ss ψ = scalar ss • action (finalFrame cut 0 [] ss)
      (TerminalChain.execute (idealSteps cut 0 ss) ψ) := by
  rw [adjacent_chain ss cut locality ss 0 (by simp)]
  exact chain_exact cut 0 [] ss ψ

noncomputable def leftRows (ls : List (OldSite W)) (v : Wire → Bool) := ls.map fun s =>
  leftSite s (left s none) v
noncomputable def rightRows (cut : W → Bool) (ls rs : List (OldSite W)) (v : Wire → Bool) := rs.map fun s =>
  rightSite s (right cut ls s) v

noncomputable def sites (cut : ℕ → W → Bool) (j : ℕ) (v : Wire → Bool) :
    List (Poly W) → List (List (Site W))
  | [] => []
  | [l] => [leftRows (number j l) v]
  | l::r::tail =>
    let ls := number j l
    let rs := number (j+1) r
    leftRows ls v :: rightRows (cut (j+1)) ls rs v :: sites cut (j+2) v tail

theorem sites_axes (cut : ℕ → W → Bool) (j : ℕ) (v : Wire → Bool) (ps : List (Poly W)) :
    (sites cut j v ps).map (List.map Site.axes) = ps := by
  have left_eq (l : Poly W) (j : ℕ) :
      (leftRows (number j l) v).map Site.axes = l := by
    change ((number j l).map _).map _ = _
    rw [List.map_map]; exact number_axes ..
  have right_eq (r : Poly W) (j : ℕ) (c : W → Bool) (ls : List (OldSite W)) :
      (rightRows c ls (number j r) v).map Site.axes = r := by
    change ((number j r).map _).map _ = _
    rw [List.map_map]; exact number_axes ..
  induction ps using List.twoStepInduction generalizing j with
  | nil => rfl
  | singleton l => simp [sites,left_eq]
  | cons_cons l r tail ih => simp [sites,left_eq,right_eq,ih]

noncomputable def oldSteps [Fintype W] (cut : ℕ → W → Bool) (j : ℕ) :
    List (Poly W) → List (TerminalChain.Step W)
  | [] => []
  | p::ps => ⟨p,TerminalChain.boundary (cut (j+1))⟩ :: oldSteps cut (j+1) ps

private theorem oldSteps_eq [Fintype W] (cut : ℕ → W → Bool) (j : ℕ) (ss : List (List (Site W))) :
    oldSteps cut j (ss.map (List.map Site.axes)) = idealSteps cut j ss := by
  induction ss generalizing j with
  | nil => rfl
  | cons a ss ih => simp [oldSteps,idealSteps,ih]

/-- Applies to the concrete site addresses and the two frame compilers of
the paper pass. The incoming offsets range only over adjacent occurrences. -/
theorem generated_branch [Fintype W] (cut : ℕ → W → Bool) (ps : List (Poly W)) (v : Wire → Bool)
    (locality : CutLocal ps cut) (ψ : Ket W) :
    let ss := sites cut 0 v ps
    readAt cut (adjacentMask ss cut) 0 ss ψ = scalar ss • action (finalFrame cut 0 [] ss)
      (TerminalChain.execute (oldSteps cut 0 ps) ψ) := by
  intro ss
  have src := sites_axes cut 0 v ps
  rw [← src,oldSteps_eq]
  exact local_chain_exact ss cut (by simpa only [ss,src] using locality) ψ

private theorem parity_flat (ls : List β) (f : β → List Bool) :
    Junction.parity (ls.flatMap f) = Junction.parity (ls.map (fun t => Junction.parity (f t))) := by
  induction ls with
  | nil => rfl
  | cons s ls ih => simp only [List.flatMap_cons,List.map_cons,par_append,ih]; rfl

private theorem filter_parity (xs : List β) (f p : β → Bool) :
    Junction.parity ((xs.filter p).map f) = Junction.parity (xs.map (fun x => p x && f x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a
    · simpa [h,Junction.parity] using ih
    · simpa [h,Junction.parity] using congrArg (xor (f a)) ih

def hits (ss : List (OldSite W)) (f : (s : OldSite W) → Fin s.axes.length → Bool) (cut : W → Bool) (w : W) :=
  Junction.parity (ss.flatMap fun s => (((List.finRange s.axes.length).filter fun i =>
    cut w && decide (s.axes[i] = w)).map (f s)))

private theorem hits_cut (ss : List (OldSite W)) (f : (s : OldSite W) → Fin s.axes.length → Bool) (cut : W → Bool) (w : W) :
    hits ss f cut w = (cut w && hits ss f (fun _ => true) w) := by
  cases h : cut w
  · simp [hits,h,List.flatMap_def,Junction.parity]
  · simp [hits,h]

private theorem collected_map (ss : List (OldSite W)) (f : OldSite W → Site W)
    (w : W) (read : (s : OldSite W) → Fin s.axes.length → Bool)
    (letter_eq : ∀ s, (f s).letters = (List.finRange s.axes.length).map (fun i => ⟨s.axes[i],false,read s i⟩)) :
    collected (ss.map f) w = hits ss read (fun _ => true) w := by
  unfold collected mask hits
  rw [List.flatMap_map,List.map_flatMap,parity_flat,parity_flat]
  congr 1
  apply List.map_congr_left
  intro s _
  rw [filter_parity]
  have same (x y : W) : (x == y) = decide (x = y) := by
    by_cases h : x = y <;> simp [h,beq_eq_false_iff_ne.mpr]
  simp [Function.comp_def,letter_eq,List.map_map,mark,same]

/-- Read the adjacent left frame as the actual predecessor occurrence list. -/
theorem left_predecessors (cut : W → Bool) (ls : List (OldSite W)) (v : Wire → Bool) (w : W) :
    (cut w && collected (leftRows ls v) w) = Junction.parity ((predecessors cut ls w).map
      (fun t => eval ((left t.1 none).corrected t.2) v)) := by
  have h := collected_map ls (fun s => leftSite s (left s none) v) w
    (fun s i => eval ((left s none).corrected i) v) (fun _ => rfl)
  rw [show collected (leftRows ls v) w = _ from h,←hits_cut]
  simp only [hits,predecessors,List.map_flatMap,List.map_map,Function.comp_def]

/-- Incoming summands in an emitted left row gather precisely the Z records
of the previous right sites whose axis changes at this boundary. -/
theorem incoming_matches (prevCut cut : W → Bool) (ls rs : List (OldSite W)) (v : Wire → Bool) (w : W) :
    Junction.parity ((incoming cut (rs.map fun s => ⟨s,(right prevCut ls s).frame⟩) w).map
      (fun f => eval f.expand v)) = (cut w && collected (rightRows prevCut ls rs v) w) := by
  have h := collected_map rs (fun s => rightSite s (right prevCut ls s) v) w
    (fun s i => eval ((right prevCut ls s).corrected i) v) (fun _ => rfl)
  rw [show collected (rightRows prevCut ls rs v) w = _ from h,←hits_cut]
  simp only [incoming,List.flatMap_map,List.map_flatMap,List.map_map,hits,Function.comp_def]; rfl

/-- Raw physical slots of one receiving destination reproduce their early
Bell outcomes, data exits, and writes on a supported transcript. -/
structure Copies (s : OldSite W) (dst : SiteId) (v : Wire → Bool) : Prop where
  write : ∀ i : Fin s.axes.length, v (.write s.id i (some dst)) = v (.write s.id i none)
  exit : ∀ i : Fin s.axes.length, v (.dataExit s.id i (some dst)) = v (.dataExit s.id i none)
  early : ∀ sub ∈ subsets s.axes.length, ∀ j, v (.early s.id (sub.map Fin.val) j (some dst)) = v (.early s.id (sub.map Fin.val) j none)

omit [DecidableEq W] in
theorem Copies.frame {s : OldSite W} {dst : SiteId} {v : Wire → Bool} (c : Copies s dst v) (i : Fin s.axes.length) :
    eval ((left s (some dst)).corrected i) v = eval ((left s none).corrected i) v := by
  have sing sub (h : sub ∈ subsets s.axes.length) :
      eval ((left s (some dst)).singlet sub) v = eval ((left s none).singlet sub) v := by
    simp [Left.singlet,eval_select,graphPhase,quadratic,Junction.eval_sum,eval_mul,eval_lit,
      List.map_map,Function.comp_def,left,c.write,c.early sub h]
  simp only [Left.corrected,eval_add,eval_lit,Junction.eval_sum,List.map_map,Function.comp_def,left]
  rw [c.exit]
  congr 2
  apply List.map_congr_left
  intro sub h
  exact sing sub (List.mem_filter.mp h).1

/-- Copy agreement is needed only for the records actually consumed at this
right receiver. The native write bit remains the extra flip of its probe. -/
theorem inherited_from_frames (cut : W → Bool) (ls : List (OldSite W)) (r : OldSite W)
    (i : Fin r.axes.length) (v : Wire → Bool)
    (copies : ∀ s ∈ ls, r.axes[i] ∈ s.axes → cut r.axes[i] → ∀ j,
      eval ((left s (some r.id)).corrected j) v = eval ((left s none).corrected j) v) :
    eval (inherited cut ls r i) v =
      xor (v (.write r.id i none)) (cut r.axes[i] && collected (leftRows ls v) r.axes[i]) := by
  have h := collected_map ls (fun s => leftSite s (left s none) v) r.axes[i]
    (fun s i => eval ((left s none).corrected i) v) (fun _ => rfl)
  rw [show collected (leftRows ls v) r.axes[i] = _ from h,← hits_cut]
  simp only [inherited,eval_add,eval_lit,Junction.eval_sum,predecessors,List.map_flatMap,List.map_map,hits]
  congr 2
  simp only [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro s hs
  apply List.map_congr_left
  intro j hj
  obtain ⟨on,e⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hj).2
  exact (copies s hs ((of_decide_eq_true e) ▸ List.getElem_mem (l := s.axes) j.isLt) on) j

theorem inherited_matches (cut : W → Bool) (ls : List (OldSite W)) (r : OldSite W)
    (i : Fin r.axes.length) (v : Wire → Bool)
    (copies : ∀ s ∈ ls, r.axes[i] ∈ s.axes → cut r.axes[i] → Copies s r.id v) :
    eval (inherited cut ls r i) v =
      xor (v (.write r.id i none)) (cut r.axes[i] && collected (leftRows ls v) r.axes[i]) :=
  inherited_from_frames cut ls r i v fun s hs h on j => (copies s hs h on).frame j

end DepthReduction.Pairing.Branch

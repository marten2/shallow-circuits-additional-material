module

public import DepthReduction.Uniform.TerminalMergeExitSignature
public import DepthReduction.Uniform.TerminalMergeExitCompile
public import DepthReduction.Uniform.TerminalMergeRuntimeExit

/-! # Join the emitted exit to the phase-exact correction compiler -/

@[expose] public section

namespace DepthReduction.Uniform.TerminalMergeReceiver

open Bank Circuit CircuitCode Manuscript Manuscript.Pair Merge Paper.Composition
open TerminalInput TerminalMergeRecords TerminalMergeSchedule TerminalMergeBanks TerminalNameFlatten
open TransferExecutor

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Merge.decRes

private theorem bankTape_injective : Function.Injective nestedNameTape := by
  intro x y same
  have pieces := congrArg Input.toList same
  simp only [nestedNameTape,Input.toList_ofList] at pieces
  let get := getList (getList getNat)
  have getTerm : ∀ a rest, getList getNat (putTerm a ++ rest) = some (a,rest) :=
    getList_putList putNat getNat getNat_putNat
  have getBank : ∀ a rest, get (putBank a ++ rest) = some (a,rest) :=
    getList_putList putTerm _ getTerm
  have eq := congrArg (fun z => getList get (z ++ [])) pieces
  rw [getList_putList putBank get getBank,getList_putList putBank get getBank,Option.some.injEq,Prod.mk.injEq] at eq
  exact eq.1

/-- Two selected exit witnesses for the same source bank use the same
physical receiver. The argument preserves occurrence order, including
duplicate monomials. -/
theorem ordinaryExitSelected_source {n k : ℕ} (p : Program (Fin n))
    (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (i : Fin k)
    {bs : List (Poly (Merge.Sym (ordinaryPreparationSet p ord k i).state.chain))}
    (h : List.Forall₂ List.Perm bs (symBanks (ordinaryPreparationSet p ord k i).state.chain))
    (symbolic : let a := ordinaryPreparationSet p ord k i
      (rawMergedBanks 12).output a.tape = nestedNameTape
        (bs.map (List.map (List.map (factorSymbolicName (fun v : a.state.chain.Register => a.name v.val)))))) :
    ordinaryCollectedSelectedExit p ord i h = ordinaryPlacedExit p ord k i := by
  let a := ordinaryRoundOriginOperand p ord i.val
  let chosen := ordinaryRoundOriginStep p ord i.val
  let old := fun v : a.state.chain.Register => a.name v.val
  have oldInj : Function.Injective old := a.injectiveName.comp Subtype.val_injective
  have enc : Function.Injective (List.map (List.map (List.map (factorSymbolicName old)))) :=
    List.map_injective_iff.mpr (List.map_injective_iff.mpr (List.map_injective_iff.mpr
      (factorSymbolicName_injective old oldInj)))
  have eq : bs = chosen.banks := enc (bankTape_injective (symbolic.symm.trans chosen.symbolic))
  cases eq
  rfl

/-- The runtime serial bytes implement exactly the same ordered exits
whose correction word is compiled below. -/
theorem ordinaryRuntimeExit_exact (K : ℕ) :
    ∃ C E : ℕ, ∀ {n : ℕ} (p : Program (Fin n))
      (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (_ : (p.length+1)^2 ≤ K*(n+2).log2),
      let root := Input.ofList (encode p).bits
      ∀ k, k ≤ ordinaryMergeRoundCount.eval root 0+1 →
        let W := ordinaryCollectedDenseWidth p ord k
        let tick := ordinaryExitTick C E k root
        ∃ (bytes : List Bool) (last : RuntimeExit.Control) (q : Program (Fin W)),
          Runs tick (.ready .start) bytes (.ready last) ∧ tick (.ready last) = none ∧
          read bytes = some ⟨W,q⟩ ∧ CliffordProgram q ∧
          ∀ ξ, run (q.map (Layer.rename (ordinaryDenseCollectedChart p ord k))) ξ =
            run ((ordinaryExitChronology k).flatMap (ordinaryPlacedExit p ord k)) ξ := by
  obtain ⟨C,E,h⟩ := ordinaryCompilerGraph_shallow_tape_bound K
  refine ⟨C,E,?_⟩
  intro n p ord shallow root k valid W tick
  let j := ordinaryMergeRoundCount.eval root 0
  have nFit : n ≤ root.length := by
    change n ≤ (encode p).bits.length
    simp [bits,encode,putNat,putList]
  have bound (v : MergeVertex j) : (compilerGraphTape j root v).length ≤ C*(root.length+2)^E :=
    ((h p ord shallow v).2).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have fits := paddedCompilerGraphFits_of_bound j C E root bound
  obtain ⟨bs,perm,src,bytes,last,q,exactSrc,trace,done,decode,dep,cl,action⟩ :=
    ordinaryRuntimeExit_exact_of_fits p ord C E k valid fits
  have selected : (fun i => ordinaryCollectedSelectedExit p ord i (perm i)) = ordinaryPlacedExit p ord k :=
    funext (fun i => ordinaryExitSelected_source p ord i (perm i) (exactSrc i).1)
  exact ⟨bytes,last,q,trace,done,decode,cl,fun ξ => by
    rw [action,selected,ordinaryExitChronology]⟩

variable {n : ℕ} (p : Program (Fin n)) (ord : ∀ l ∈ p, ∀ g ∈ l.gates, Seed.ordinary g) (k : ℕ)

local notation "ambient" => OrdinaryEntryAmbient p ord k
local notation "axes" => ordinaryCollectedExitAxes p ord k

/-- A phase-exact bounded-depth implementation of the actual correction
block with a cubic upper bound in the width of the collected chart. -/
theorem ordinaryExitCorrection_compile :
    let V := Fintype.card ambient
    let prog : Program (ambient ⊕ ExitCompile.Work axes) := ExitCompile.compile axes
    depth prog ≤ 22 ∧ Fintype.card (ambient ⊕ ExitCompile.Work axes) ≤ 2*V+(10+V)*V^2 ∧
      ∀ ψ, run prog (cleanInput ψ) =
        cleanInput (run ((ordinaryExitChronology k).flatMap (ordinaryPlacedExitCorrection p ord k)) ψ) := by
  intro V prog
  have count : (axes).length ≤ V := by
    simpa only [List.length_map] using (ordinaryCollectedExitAxes_ports_nodup p ord k).length_le_card
  have concat (l : List (Fin k)) :
      ExitTransfer.program (l.flatMap (ordinaryPlacedExitAxes p ord k)) =
        l.flatMap (ordinaryPlacedExitCorrection p ord k) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.flatMap_cons,← ih,← ordinaryPlacedExitAxes_program]
      unfold ExitTransfer.program
      rw [List.flatMap_append]
      exact List.map_append
  refine ⟨ExitCompile.compile_depth _,?_,?_⟩
  · exact (ExitCompile.compile_width _).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left count 10)) _)
  · intro ψ
    rw [show prog = ExitCompile.compile axes from rfl,ExitCompile.compile_exact]
    rw [ordinaryCollectedExitAxes,concat]

/-- With the routing clocks on the original wires, a clean corrected
exit is obtained by appending the compiled correction block. In particular
a four-clock realization of the disjoint pre-programs yields 26 clocks. -/
theorem ordinaryExitPreThenCompile (pre : Program ambient)
    (action : ∀ ψ, run pre ψ =
      run ((ordinaryExitChronology k).flatMap (ordinaryPlacedExitPre p ord k)) ψ) :
    let prog : Program (ambient ⊕ ExitCompile.Work axes) := parallel pre ([] : Program (ExitCompile.Work axes)) ++ ExitCompile.compile axes
    depth prog ≤ depth pre+22 ∧ ∀ ψ, run prog (cleanInput ψ) =
      cleanInput (run ((ordinaryExitChronology k).flatMap (ordinaryPlacedExit p ord k)) ψ) := by
  intro prog
  have ⟨d,_,act⟩ := ordinaryExitCorrection_compile p ord k
  constructor
  · change depth (parallel pre ([] : Program (ExitCompile.Work axes)) ++ ExitCompile.compile axes) ≤ _
    rw [show ∀ x y : Program (ambient ⊕ ExitCompile.Work axes), depth (x++y) = depth x+depth y from
      fun _ _ => List.length_append,parallel_depth]
    simp only [depth,List.length_nil,Nat.max_zero]
    exact Nat.add_le_add_left d _
  · intro ψ
    rw [show prog = parallel pre ([] : Program (ExitCompile.Work axes)) ++ ExitCompile.compile axes from rfl,
      run_append,logical_action,act,action,ordinaryPlacedExits_hoist,run_append]

end
end DepthReduction.Uniform.TerminalMergeReceiver

module

public import DepthReduction.Uniform.TerminalMergeVirtualCounter
public import DepthReduction.Uniform.TerminalMergeVirtualHandler

/-! # Compile the fixed query syntax to an explicit word continuation -/

@[expose] public section

namespace DepthReduction.Uniform.VirtualOperand.Local

open Routine

variable {cap : ℕ}

abbrev QueryArgs (cap : ℕ) := Fin cap × Fin cap
abbrev QueryRoutine (cap : ℕ) := Routine cap (QueryArgs cap) (Fin cap)

def queryArgsLayout : Layout cap (QueryArgs cap) := .prod .word .word

def endpoints (enough : 2 ≤ cap) (a b : QueryRoutine cap) : Routine cap (QueryArgs cap) (Fin cap × Fin cap × QueryArgs cap) :=
  let second := ((withInput b queryArgsLayout).carry Layout.word).mapInput
    (fun z : Fin cap × QueryArgs cap => (z.2,z.1))
  seq enough (withInput a queryArgsLayout) (second.mapOutput fun z => (z.2,z.1))

theorem endpoints_runs (enough : 2 ≤ cap) (a b : QueryRoutine cap) (t : Input)
    (x : QueryArgs cap) (u v : Fin cap) (first : a.Runs t (a.start x) u) (second : b.Runs t (b.start x) v) :
    (endpoints enough a b).Runs t ((endpoints enough a b).start x) (u,v,x) := by
  have p := withInput_runs a queryArgsLayout t x u first
  have q := carry_runs _ Layout.word t u (withInput_runs b queryArgsLayout t x v second)
  exact seq_runs enough _ _ t p (mapOutput_runs _ _ t (mapInput_runs _ _ t q))

inductive PullMode where
  | ordinary
  | atPos (k : ℕ)
  | indexed (k d : ℕ)

def PullMode.request : PullMode → ℕ → ℕ → ℕ
  | .ordinary, _, _ => 0
  | .atPos k, n, i => i % (n+2)^k
  | .indexed k d, n, i => (i % (n+2)^(k+d)) / (n+2)^d

def PullMode.position : PullMode → ℕ → ℕ → ℕ
  | .ordinary, _, i => i
  | .atPos _, _, _ => 0
  | .indexed _ d, n, i => i % (n+2)^d

def PullMode.address (degree : ℕ) : PullMode → ℕ → ℕ → ℕ → ℕ
  | .ordinary, _, _, j => j
  | .atPos k, n, i, j => Query.requestAddress k degree n i j
  | .indexed k d, n, i, j => Query.requestAddress k degree n (PullMode.request (.indexed k d) n i) j

def pullRoutine (enough : 2 ≤ cap) (mode : PullMode) (degree : ℕ)
    (outer len bit : QueryRoutine cap) : QueryRoutine cap :=
  let lengths := len.mapInput (fun x : QueryArgs cap => (x.1,wrap enough (mode.request x.1.val x.2.val)))
  let reader := bit.mapInput fun x : Fin cap × QueryArgs cap =>
    (x.2.1,wrap enough (mode.address degree x.2.1.val x.2.2.val x.1.val))
  let views := (handle enough outer queryArgsLayout reader).mapInput fun x : Fin cap × QueryArgs cap =>
    ((x.1,wrap enough (mode.position x.2.1.val x.2.2.val)),x.1,x.2)
  seq enough (withInput lengths queryArgsLayout) views

theorem pullRoutine_runs (enough : 2 ≤ cap) (mode : PullMode) (degree : ℕ)
    (outer len bit : QueryRoutine cap) (root virtual : Input) (x : QueryArgs cap) (length value : Fin cap)
    (lengthCorrect : length.val = virtual.length)
    (lengthRun : len.Runs root (len.start (x.1,wrap enough (mode.request x.1.val x.2.val))) length)
    (bitCorrect : ∀ i : Fin cap, i.val < length.val → ∃ b : Fin cap,
      bit.Runs root (bit.start (x.1,wrap enough (mode.address degree x.1.val x.2.val i.val))) b ∧
        b.val.testBit 0 = virtual.read i.val)
    (outerRun : outer.Runs virtual (outer.start (length,wrap enough (mode.position x.1.val x.2.val))) value) :
    (pullRoutine enough mode degree outer len bit).Runs root
      ((pullRoutine enough mode degree outer len bit).start x) value := by
  let lf := fun x : QueryArgs cap => (x.1,wrap enough (mode.request x.1.val x.2.val))
  let bf := fun x : Fin cap × QueryArgs cap => (x.2.1,wrap enough (mode.address degree x.2.1.val x.2.2.val x.1.val))
  let vf := fun x : Fin cap × QueryArgs cap => ((x.1,wrap enough (mode.position x.2.1.val x.2.2.val)),x.1,x.2)
  let reader := bit.mapInput bf
  have a := withInput_runs (len.mapInput lf) queryArgsLayout root x length (mapInput_runs len lf root lengthRun)
  have exactBit (i : Fin cap) (live : i.val < length.val) : ∃ b : Fin cap,
      reader.Runs root (reader.start (i,x)) b ∧ b.val.testBit 0 = virtual.read i.val := by
    obtain ⟨b,hb,h⟩ := bitCorrect i live
    exact ⟨b,mapInput_runs bit bf root hb,h⟩
  have b := handle_runs enough outer queryArgsLayout reader root virtual length x lengthCorrect exactBit outerRun
  exact seq_runs enough _ _ root a (mapInput_runs _ vf root b)

/-- All code chosen by a `Query` tree is static. Indexed virtual sources
carry the request position in a bounded word and use the same local handler. -/
def queryRoutine (enough : 2 ≤ cap) : Query → QueryRoutine cap
  | .counter m => counterRoutine enough m
  | .pullback a l b => pullRoutine enough .ordinary l.outputDegree (queryRoutine enough a) (queryRoutine enough l) (queryRoutine enough b)
  | .pullbackAt k a l b => pullRoutine enough (.atPos k) l.outputDegree (queryRoutine enough a) (queryRoutine enough l) (queryRoutine enough b)
  | .pullbackIndexed k d a l b => pullRoutine enough (.indexed k d) l.outputDegree (queryRoutine enough a) (queryRoutine enough l) (queryRoutine enough b)
  | .reindex a f => seq enough (withInput (queryRoutine enough f) queryArgsLayout)
      ((queryRoutine enough a).mapInput (fun x : Fin cap × QueryArgs cap => (x.2.1,x.1)))
  | .arithAt op l r => (endpoints enough (queryRoutine enough l) (queryRoutine enough r)).mapOutput
      (fun x => wrap enough (op.eval x.1.val x.2.1.val))
  | .addLengths l r =>
      let h := endpoints enough (queryRoutine enough l) (queryRoutine enough r)
      (h.mapInput (fun x : QueryArgs cap => (x.1,zeroWord enough))).mapOutput
        (fun x => wrap enough (x.1.val+x.2.1.val))
  | .appendBits l r a b =>
      let ls := (queryRoutine enough l).mapInput (fun x : QueryArgs cap => (x.1,zeroWord enough))
      let rs := (queryRoutine enough r).mapInput (fun x : QueryArgs cap => (x.1,zeroWord enough))
      let useActive := (select enough (queryRoutine enough a) (queryRoutine enough b)).mapInput
        (fun x : Fin cap × Fin cap × QueryArgs cap => if x.2.2.2.val < x.1.val then
          (true,x.2.2) else (false,x.2.2.1,wrap enough (x.2.2.2.val-x.1.val)))
      let next := select enough useActive (Routine.pure (.prod .word (.prod .word queryArgsLayout)) (fun _ => zeroWord enough))
      seq enough (endpoints enough ls rs)
        (next.mapInput fun x : Fin cap × Fin cap × QueryArgs cap => (decide (x.2.2.2.val < x.1.val+x.2.1.val),x))

end DepthReduction.Uniform.VirtualOperand.Local

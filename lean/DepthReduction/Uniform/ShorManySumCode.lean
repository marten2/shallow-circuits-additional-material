module

public import DepthReduction.Uniform.ShorManySum
public import DepthReduction.Uniform.ShorIntervalFrameDecode

/-! # Exact clock addresses of the clean summation schedule -/

@[expose] public section

namespace DepthReduction.Uniform.ShorManySum

open Circuit CircuitCode TerminalSource ShorIntervalSource
open Manuscript.Pair (map_rename_rename rename_congr)

def prefixOffset (r n : ℕ) : ℕ := r*n+n
def carryOffset (r n : ℕ) : ℕ := prefixOffset r n+(r+1)*n

def siteAddress (r n j k : ℕ) : ℕ :=
  if k < n then j*n+k
  else if k < n+n then prefixOffset r n+j*n+(k-n)
  else if k < n+n+n then prefixOffset r n+(j+1)*n+(k-(n+n))
  else carryOffset r n+(k-(n+n+n))

def flatPorts {r n : ℕ} (j : Fin r) : Fin (ShorCleanAdder.flatWidth n) ↪ Fin (width r n) :=
  (ShorCleanAdder.numbered n).symm.toEmbedding.trans ((ports (n := n) j).trans (chart r n).toEmbedding)

theorem siteAddress_eq {r n : ℕ} (j : Fin r) (u : Fin (ShorCleanAdder.flatWidth n)) :
    siteAddress r n j.val u.val = (flatPorts j u).val := by
  obtain ⟨i,rfl⟩ := (ShorCleanAdder.numbered n).surjective u
  change siteAddress r n j.val ((ShorCleanAdder.numbered n) i).val =
    ((chart r n) (ports j ((ShorCleanAdder.numbered n).symm ((ShorCleanAdder.numbered n) i)))).val
  rw [Equiv.symm_apply_apply]
  rcases i with (((i|i)|i)|i)
  · change siteAddress r n j.val i.val = i.val+n*j.val
    rw [siteAddress,ite_eq_left i.isLt]
    ring
  · have h := i.isLt
    change siteAddress r n j.val (n+i.val) = r*n+n+(i.val+n*j.val)
    rw [siteAddress,ite_eq_right (by omega),ite_eq_left (by omega),prefixOffset]
    rw [Nat.add_sub_cancel_left]
    ring
  · have h := i.isLt
    change siteAddress r n j.val (n+n+i.val) = r*n+n+(i.val+n*(j.val+1))
    rw [siteAddress,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),prefixOffset]
    rw [Nat.add_sub_cancel_left]
    ring
  · change siteAddress r n j.val (n+n+n+i.val) = r*n+n+((r+1)*n+i.val)
    rw [siteAddress,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),carryOffset,
      prefixOffset,Nat.add_sub_cancel_left]
    omega

def siteClocks (r n : ℕ) (j : ℕ) : List (List GateCode) :=
  (ShorCleanAdder.code n).clocks.map (List.map (GateCode.mapWires (siteAddress r n j)))

theorem siteClocks_decode {r n : ℕ} (j : Fin r) :
    (siteClocks r n j.val).mapM (decodeClock (width r n)) =
      some ((site j).map (Layer.rename (chart r n).toEmbedding)) := by
  have p := clocks_decode_rename (flatPorts j) (siteAddress r n j.val) (siteAddress_eq j)
    (encode (ShorCleanAdder.flatProgram n)).clocks (ShorCleanAdder.flatProgram n)
    (decode_encode _)
  rw [siteClocks,ShorCleanAdder.code_encode,p]
  congr 1
  unfold ShorCleanAdder.flatProgram site
  rw [map_rename_rename,map_rename_rename]
  apply rename_congr
  intro i
  change chart r n (ports j ((ShorCleanAdder.numbered n).symm ((ShorCleanAdder.numbered n) i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

def gatherAddress (r n k : ℕ) : ℕ :=
  if k < n then prefixOffset r n+r*n+k else r*n+(k-n)

def flatGatherPorts (r n : ℕ) : Fin (n+n) ↪ Fin (width r n) :=
  finSumFinEquiv.symm.toEmbedding.trans ((answerPorts r n).trans (chart r n).toEmbedding)

theorem gatherAddress_eq (r n : ℕ) (u : Fin (n+n)) :
    gatherAddress r n u.val = (flatGatherPorts r n u).val := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n+n)).surjective u
  change gatherAddress r n (finSumFinEquiv i).val =
    (chart r n (answerPorts r n (finSumFinEquiv.symm (finSumFinEquiv i)))).val
  rw [Equiv.symm_apply_apply]
  rcases i with i|i
  · change gatherAddress r n i.val = r*n+n+(i.val+n*r)
    rw [gatherAddress,ite_eq_left i.isLt,prefixOffset]
    ring
  · change gatherAddress r n (n+i.val) = r*n+i.val
    rw [gatherAddress,ite_eq_right (by omega),Nat.add_sub_cancel_left]

/-- The gate count is exactly the word width, including the zero-width case. -/
def gatherClocks (r n : ℕ) : List (List GateCode) :=
  [(List.range n).map fun i => .fanout (prefixOffset r n+r*n+i) [r*n+i]]

private theorem singletonFanout {n : ℕ} (i : Fin n) :
    generatedGate (some : Fin n → Option (Fin n)) i =
      Gate.fanout (.inl i) {Sum.inr i} (by simp) := by
  rw [generatedGate_eq]
  have e : Scatter.targets (some : Fin n → Option (Fin n)) i = {Sum.inr i} := by
    ext j
    rcases j with j|j <;> simp [Scatter.targets,eq_comm]
  simp [Scatter.gate,e]

private theorem gatherLocalCode (n : ℕ) :
    (encode ([(generatedLayer (some : Fin n → Option (Fin n))).rename finSumFinEquiv.toEmbedding]
      : Program (Fin (n+n)))).clocks =
    [(List.range n).map (fun i => .fanout i [n+i])] := by
  congr 1
  simp only [encode,List.map_cons,List.map_nil,List.cons.injEq,and_true]
  change (((List.finRange n).map (generatedGate some)).map (Gate.rename finSumFinEquiv.toEmbedding)).map GateCode.encode = _
  have rangeVal : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intro k a b
    simp
  rw [← rangeVal]
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i _
  rw [singletonFanout]
  simp only [Gate.rename,GateCode.encode,Finset.map_singleton,Equiv.toEmbedding_apply,
    finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Fin.val_castAdd]
  congr 1
  have only : (List.finRange (n+n)).filter (· ∈ ({Fin.natAdd n i} : Finset _)) = [Fin.natAdd n i] := by
    apply List.Perm.eq_singleton
    apply List.perm_of_nodup_nodup_toFinset_eq ((List.nodup_finRange _).filter _) (by simp)
    ext j
    simp
  rw [only]
  rfl

theorem gatherClocks_decode (r n : ℕ) :
    (gatherClocks r n).mapM (decodeClock (width r n)) =
      some ((gather r n).map (Layer.rename (chart r n).toEmbedding)) := by
  let p : Program (Fin (n+n)) :=
    [(generatedLayer (some : Fin n → Option (Fin n))).rename finSumFinEquiv.toEmbedding]
  have h := clocks_decode_rename (flatGatherPorts r n) (gatherAddress r n) (gatherAddress_eq r n)
    (encode p).clocks p (decode_encode p)
  have clocks : ((encode p).clocks.map (List.map (GateCode.mapWires (gatherAddress r n)))) =
      gatherClocks r n := by
    dsimp only [p]
    rw [gatherLocalCode,gatherClocks]
    simp only [List.map_cons,List.map_nil,List.map_map,Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro i hi
    have bit := List.mem_range.mp hi
    simp [GateCode.mapWires,gatherAddress,bit,show ¬ n+i<n by omega]
  rw [clocks] at h
  rw [h]
  congr 1
  change ([(generatedLayer (some : Fin n → Option (Fin n)))].map (Layer.rename finSumFinEquiv.toEmbedding)).map
    (Layer.rename (flatGatherPorts r n)) = _
  unfold gather
  rw [map_rename_rename,map_rename_rename]
  apply rename_congr
  intro i
  change chart r n (answerPorts r n (finSumFinEquiv.symm (finSumFinEquiv i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

def code (r n : ℕ) : CircuitCode :=
  ⟨width r n,
    (List.range r).flatMap (siteClocks r n) ++ gatherClocks r n ++
      (List.range r).reverse.flatMap (siteClocks r n)⟩

private theorem clocks_up (r n m : ℕ) (h : m ≤ r) :
    ((List.range m).flatMap (siteClocks r n)).mapM (decodeClock (width r n)) =
      some ((up r n m h).map (Layer.rename (chart r n).toEmbedding)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [up,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.mapM_append,ih,siteClocks_decode (n := n) ⟨m,by omega⟩,List.map_append]
    rfl

private theorem clocks_down (r n m : ℕ) (h : m ≤ r) :
    ((List.range m).reverse.flatMap (siteClocks r n)).mapM (decodeClock (width r n)) =
      some ((down r n m h).map (Layer.rename (chart r n).toEmbedding)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [down,List.range_succ,List.reverse_append,List.flatMap_append,List.reverse_singleton,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mapM_append,ih,
      siteClocks_decode (n := n) ⟨m,by omega⟩,List.map_append]
    rfl

theorem code_decode (r n : ℕ) : (code r n).decode = some (flatProgram r n) := by
  change ((List.range r).flatMap (siteClocks r n) ++ gatherClocks r n ++
    (List.range r).reverse.flatMap (siteClocks r n)).mapM (decodeClock (width r n)) = _
  rw [List.mapM_append,List.mapM_append,clocks_up r n r le_rfl,gatherClocks_decode,clocks_down r n r le_rfl]
  simp [flatProgram,program,List.map_append]

end DepthReduction.Uniform.ShorManySum

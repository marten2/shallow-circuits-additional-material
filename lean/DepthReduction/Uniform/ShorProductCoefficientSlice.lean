module

public import DepthReduction.Uniform.ShorProductBasisTape

/-! # Virtual factor rows for an auxiliary prime block

A factor matrix with a unary block-width and block-index trailer
determines one contiguous interval of rows. The slice reuses its
binary cells through a position query and presents the standard
factor-tape layout to the checked product residue scanner.
-/

@[expose] public section

namespace DepthReduction.Uniform.ShorProductCoefficientSlice

open CircuitCode SerializedScan ShorPowerTape ShorArithmeticTape
open ShorProductBasisTape ShorProductPrimePool ShorProductPrimeQuery ShorProductResidues
open DepthReduction.Exact.DyadicCatalysis

def sliceInput {r w : ℕ} (bits : Fin r × Fin w → Bool) (width block : ℕ) : Input :=
  factorTape bits (putNat width ++ putNat block)

def readSlice : Code 5 :=
  .seq (unary 0 1) (.seq (unary 0 2) (.seq
    (.set 0 (.arith .add (.reg 0) (.arith .mul (.reg 1) (.reg 2))))
    (.seq (unary 0 3) (unary 0 4))))

private theorem readSlice_correct {r w : ℕ} (bits : Fin r × Fin w → Bool) (width block pos : ℕ) :
    let t := sliceInput bits width block
    let cap := (t.length+2)^2
    let h : 0 < cap := by positivity
    let s := readSlice.run h t pos (fun _ => ⟨0,h⟩)
    (s 1).val = r ∧ (s 2).val = w ∧ (s 3).val = width ∧ (s 4).val = block := by
  let t := sliceInput bits width block
  let cap := (t.length+2)^2
  have large : 1 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  have fits : t.length < cap := by dsimp [cap]; nlinarith
  have h : 0 < cap := by omega
  let z : Fin 5 → Fin cap := fun _ => ⟨0,h⟩
  let a := (unary 0 1).run h t pos z
  let b := (unary 0 2).run h t pos a
  let c := (.set 0 (.arith .add (.reg 0) (.arith .mul (.reg 1) (.reg 2))) : Code 5).run h t pos b
  let d := (unary 0 3).run h t pos c
  let e := (unary 0 4).run h t pos d
  let records := List.ofFn (bits ∘ (finProdFinEquiv : (Fin r × Fin w) ≃ Fin (r*w)).symm)
  let front := putNat r ++ putNat w ++ records
  have len := factorTape_length bits (putNat width ++ putNat block)
  change t.length = _ at len
  obtain ⟨a0,a1,_⟩ := unary_correct t pos large z 0 1 (by decide) []
    (putNat w ++ records ++ putNat width ++ putNat block) r
    (by simp [t,sliceInput,factorTape,records,List.append_assoc]) fits rfl
  obtain ⟨b0,b2,bf⟩ := unary_correct t pos large a 0 2 (by decide) (putNat r)
    (records ++ putNat width ++ putNat block) w
    (by simp [t,sliceInput,factorTape,records,List.append_assoc]) fits
    (by simpa only [List.length_nil,Nat.zero_add] using a0)
  have rb : (b 1).val = r := (congrArg Fin.val (bf 1 (by decide) (by decide))).trans a1
  have wb : (b 2).val = w := b2
  have kb : (b 0).val = r+w+2 := by rw [b0]; simp [putNat]; omega
  have c0 : (c 0).val = front.length := by
    change (((b 0).val+((b 1).val*(b 2).val)%cap)%cap) = _
    rw [kb,rb,wb,Nat.mod_eq_of_lt (show r*w < cap by omega),
      Nat.mod_eq_of_lt (show r+w+2+r*w < cap by omega)]
    simp [front,putNat,records]
    omega
  have c1 : (c 1).val = r := by simp [c,Code.run,rb]
  have c2 : (c 2).val = w := by simp [c,Code.run,wb]
  obtain ⟨d0,d3,df⟩ := unary_correct t pos large c 0 3 (by decide) front (putNat block) width
    (by simp [t,sliceInput,factorTape,front,records,List.append_assoc]) fits c0
  obtain ⟨_,e4,ef⟩ := unary_correct t pos large d 0 4 (by decide) (front ++ putNat width) [] block
    (by simp [t,sliceInput,factorTape,front,records,List.append_assoc]) fits
      (by simpa only [List.length_append] using d0)
  change (e 1).val = r ∧ (e 2).val = w ∧ (e 3).val = width ∧ (e 4).val = block
  exact ⟨(congrArg Fin.val ((ef 1 (by decide) (by decide)).trans (df 1 (by decide) (by decide)))).trans c1,
    (congrArg Fin.val ((ef 2 (by decide) (by decide)).trans (df 2 (by decide) (by decide)))).trans c2,
    (congrArg Fin.val (ef 3 (by decide) (by decide))).trans d3,e4⟩

def sliceWidth : Query := .counter ⟨4,1,.seq readSlice (.set 0 (.reg 3))⟩

def sliceWordWidth : Query := .counter ⟨4,1,.seq readSlice (.set 0 (.reg 2))⟩

def sliceUnary (q : Query) : Transducer :=
  (unaryLengthOutput 0).comp ⟨q,.counter ⟨0,1,.skip⟩⟩

theorem sliceUnary_output (q : Query) (t : Input) :
    (sliceUnary q).output t = Input.ofList (putNat (q.eval t 0)) := by
  rw [sliceUnary,Transducer.comp_output,unaryLengthOutput_correct 0 (Nat.zero_le _)]
  rfl

def sliceStart : Expr 5 :=
  .arith .add (.arith .add (.arith .add (.reg 1) (.reg 2)) (.const 2))
    (.arith .mul (.arith .mul (.reg 4) (.reg 3)) (.reg 2))

def sliceCells : Transducer :=
  ⟨.counter ⟨4,1,.seq readSlice (.set 0 (.arith .mul (.reg 3) (.reg 2)))⟩,
    .counter ⟨4,1,.seq readSlice (.set 0 (.bit (.arith .add sliceStart .position)))⟩⟩

private theorem sliceCells_length {r w : ℕ} (bits : Fin r × Fin w → Bool) (width block : ℕ)
    (fits : (block+1)*width ≤ r) :
    (sliceCells.output (sliceInput bits width block)).length = width*w := by
  let t := sliceInput bits width block
  let cap := (t.length+2)^2
  have h : 0 < cap := by positivity
  let s := readSlice.run h t 0 (fun _ => ⟨0,h⟩)
  have ht := factorTape_length bits (putNat width ++ putNat block)
  change t.length = _ at ht
  have hw : width ≤ r := by
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < block+1)).trans fits
  have prod := Nat.mul_le_mul_right w hw
  have large : t.length < cap := by dsimp [cap]; nlinarith
  obtain ⟨_,wEq,kEq,_⟩ := readSlice_correct bits width block 0
  change ((s 3).val*(s 2).val)%cap = _
  rw [show (s 3).val = width from kEq,show (s 2).val = w from wEq,
    Nat.mod_eq_of_lt (show width*w < cap by omega)]

private theorem sliceCell_eval {r w : ℕ} (bits : Fin r × Fin w → Bool) (width block : ℕ)
    (fits : (block+1)*width ≤ r) (i : Fin width) (j : Fin w) :
    let t := sliceInput bits width block
    (sliceCells.bitQuery.eval t (w*i.val+j.val)).testBit 0 =
      bits (⟨block*width+i.val,by
        rw [Nat.add_mul,Nat.one_mul] at fits
        exact (Nat.add_lt_add_left i.isLt _).trans_le fits⟩,j) := by
  let t := sliceInput bits width block
  let cap := (t.length+2)^2
  let pos := w*i.val+j.val
  have positive : 0 < cap := by positivity
  let s := readSlice.run positive t pos (fun _ => ⟨0,positive⟩)
  have large : t.length+1 < cap := by dsimp [cap]; nlinarith
  have ht := factorTape_length bits (putNat width ++ putNat block)
  change t.length = _ at ht
  rw [Nat.add_mul,Nat.one_mul] at fits
  have hlow : block*width+i.val < r := (Nat.add_lt_add_left i.isLt _).trans_le fits
  let row : Fin r := ⟨block*width+i.val,hlow⟩
  have haddress : r+w+2+w*row.val+j.val < t.length := by
    have hm := Nat.mul_le_mul_left w row.isLt
    change w*(row.val+1) ≤ w*r at hm
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm w r] at hm
    omega
  have key : r+w+2+block*width*w+pos = r+w+2+w*row.val+j.val := by dsimp [pos,row]; ring
  have pq : r+w+2+block*width*w+pos < cap := by rw [key]; omega
  have pfit : pos < cap := by omega
  obtain ⟨rr,ww,kk,bb⟩ := readSlice_correct bits width block pos
  have start : (sliceStart.eval positive t pos s).val = r+w+2+block*width*w := by
    have bfit : block*width < cap := by omega
    change ((((s 1).val+(s 2).val)%cap+2%cap)%cap+
      ((((s 4).val*(s 3).val)%cap)*(s 2).val)%cap)%cap = _
    rw [show (s 1).val = r from rr,show (s 2).val = w from ww,show (s 3).val = width from kk,
      show (s 4).val = block from bb,Nat.mod_eq_of_lt (show r+w < cap by omega),
      Nat.mod_eq_of_lt (show 2 < cap by omega),Nat.mod_eq_of_lt (show r+w+2 < cap by omega),
      Nat.mod_eq_of_lt bfit,Nat.mod_eq_of_lt (show block*width*w < cap by omega),
      Nat.mod_eq_of_lt (show r+w+2+block*width*w < cap by omega)]
  change ((t.read (((sliceStart.eval positive t pos s).val+pos%cap)%cap)).toNat%cap).testBit 0 = _
  rw [start,Nat.mod_eq_of_lt pfit,Nat.mod_eq_of_lt pq,key]
  have source := factorTape_read bits (putNat width ++ putNat block) row j
  change t.read (r+w+2+w*row.val+j.val) = _ at source
  rw [source]
  cases bits (row,j) <;> simp [Nat.mod_eq_of_lt (show 1 < cap by omega)]

def blockSlice : Transducer :=
  ((sliceUnary sliceWidth).append (sliceUnary sliceWordWidth)).append sliceCells

def sliceBits {r w : ℕ} (bits : Fin r × Fin w → Bool) {width block : ℕ}
    (fits : (block+1)*width ≤ r) (i : Fin width × Fin w) : Bool :=
  bits (⟨block*width+i.1.val,by
    rw [Nat.add_mul,Nat.one_mul] at fits
    exact (Nat.add_lt_add_left i.1.isLt _).trans_le fits⟩,i.2)

theorem blockSlice_output {r w : ℕ} (bits : Fin r × Fin w → Bool) (width block : ℕ)
    (fits : (block+1)*width ≤ r) :
    blockSlice.output (sliceInput bits width block) = factorTape (sliceBits bits fits) [] := by
  let t := sliceInput bits width block
  obtain ⟨_,ww,kk,_⟩ := readSlice_correct bits width block 0
  have k : sliceWidth.eval t 0 = width := kk
  have wv : sliceWordWidth.eval t 0 = w := ww
  let fields := List.ofFn (sliceBits bits fits ∘ (finProdFinEquiv : (Fin width × Fin w) ≃ Fin (width*w)).symm)
  have fieldLen : (Input.ofList fields).length = width*w := List.length_ofFn
  let out := sliceCells.output t
  have len : out.length = width*w := sliceCells_length bits width block fits
  have cells : out = Input.ofList fields := by
    apply Input.eq_of_read (len.trans fieldLen.symm)
    intro v
    by_cases inside : v < width*w
    · have hp : v < out.length := by rwa [len]
      have hx : v < (Input.ofList fields).length := by rwa [fieldLen]
      rw [Input.read,dite_eq_left hp,Input.read,dite_eq_left hx]
      let atRow := (finProdFinEquiv : (Fin width × Fin w) ≃ Fin (width*w)).symm ⟨v,inside⟩
      have coin : w*atRow.1.val+atRow.2.val = v := by
        have e := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨v,inside⟩)
        change atRow.2.val+w*atRow.1.val = v at e
        rwa [Nat.add_comm] at e
      have hf : v < fields.length := hx
      change (sliceCells.bitQuery.eval t v).testBit 0 = fields[v]'hf
      have value := sliceCell_eval bits width block fits atRow.1 atRow.2
      change (sliceCells.bitQuery.eval t (w*atRow.1.val+atRow.2.val)).testBit 0 = sliceBits bits fits atRow at value
      rw [coin] at value
      have item : fields[v]'hf = sliceBits bits fits atRow := by
        change (List.ofFn (sliceBits bits fits ∘
          (finProdFinEquiv : (Fin width × Fin w) ≃ Fin (width*w)).symm))[v]'hf = _
        rw [List.getElem_ofFn]
        rfl
      exact value.trans item.symm
    · rw [Input.read,dite_eq_right (by rwa [len]),Input.read,dite_eq_right (by rwa [fieldLen])]
  change blockSlice.output t = _
  rw [blockSlice,Transducer.append_output,Transducer.append_output,sliceUnary_output,sliceUnary_output,k,wv]
  rw [show sliceCells.output t = _ from cells,Input.append_ofList,Input.append_ofList]
  simp [factorTape,fields]

def blockResidue : Query := .pullback productResidue blockSlice.lengthQuery blockSlice.bitQuery

def blockResiduePosition (t : Input) (deleted q : ℕ) : ℕ :=
  productResiduePosition (blockSlice.output t) deleted q

theorem blockResidue_eval {r w : ℕ} (bits : Fin r × Fin w → Bool) (width block : ℕ)
    (fits : (block+1)*width ≤ r) (deleted q : ℕ) (valid : deleted ≤ width)
    (qpos : 0 < q) (qFit : q ≤ auxiliaryBound (factorTape (sliceBits bits fits) [])) :
    let t := sliceInput bits width block
    blockResidue.eval t (blockResiduePosition t deleted q) =
      (∏ i : Fin width, if i.val = deleted then 1 else
        (wordValue (fun j => sliceBits bits fits (i,j))).toNat)%q := by
  dsimp only
  change productResidue.eval (blockSlice.output _) (productResiduePosition (blockSlice.output _) _ _) = _
  rw [blockSlice_output bits width block fits,productResidue_eval _ _ _ _ valid qpos qFit]

theorem blockSlice_workspace :
    ∃ C : ℕ, ∀ n, blockSlice.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, blockSlice.workspaceBits_le⟩

theorem blockResidue_workspace :
    ∃ C : ℕ, ∀ n, blockResidue.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, blockResidue.workspaceBits_le⟩


/-- The slice input consists of the already generated matrix followed
by its two bounded selection fields. -/
def preparedBlock (lower blocks width : ℕ) (block : Fin blocks) : Input :=
  (generatedBasisTape.output (poolHeader lower (blocks*width))).append
    (Input.ofList (putNat width ++ putNat block.val))

theorem preparedBlock_eval (lower blocks width : ℕ) (block : Fin blocks)
    (deleted q : ℕ) (valid : deleted ≤ width) (qpos : 0 < q)
    (qFit : q ≤ primePoolBound lower (blocks*width)) :
    let t := preparedBlock lower blocks width block
    blockResidue.eval t (blockResiduePosition t deleted q) =
      (∏ i : Fin width, if i.val = deleted then 1 else auxiliaryBlock lower blocks width block i)%q := by
  let count := blocks*width
  let w := basisWidth lower count
  let words := basisWords lower count
  let bits : Fin count × Fin w → Bool := fun x => (words x.1).getLsbD x.2.val
  have fits : (block.val+1)*width ≤ count := Nat.mul_le_mul_right _ block.isLt
  have form : preparedBlock lower blocks width block = sliceInput bits width block.val := by
    rw [preparedBlock,generatedBasisTape_output]
    simp [sliceInput,factorTape,bits,words,count,w,Input.append_ofList,List.append_assoc]
  let sliced := factorTape (sliceBits bits fits) []
  have bound : q ≤ auxiliaryBound sliced := by
    have wlow : primePoolBound lower count ≤ w := by dsimp [w,basisWidth]; omega
    have wlen : w ≤ sliced.length+2 := by
      dsimp only [sliced]
      rw [factorTape_length]
      omega
    exact (qFit.trans (wlow.trans wlen)).trans (Nat.le_self_pow (by decide) _)
  dsimp only
  rw [form,blockResidue_eval bits width block.val fits deleted q valid qpos bound]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases branch : i.val = deleted
  · simp [branch]
  · simp only [branch,ite_false]
    let row : Fin count := finProdFinEquiv (block,i)
    have word : wordValue (fun j => sliceBits bits fits (i,j)) = words row := by
      have global : block.val*width+i.val = row.val := by
        change block.val*width+i.val = i.val+width*block.val
        ring
      let sub : Fin count := ⟨block.val*width+i.val, by
        rw [Nat.add_mul,Nat.one_mul] at fits
        exact (Nat.add_lt_add_left i.isLt _).trans_le fits⟩
      have eq (j : Fin w) : sliceBits bits fits (i,j) = (words sub).getLsbD j.val := rfl
      have same : (fun j => sliceBits bits fits (i,j)) = fun j : Fin w => (words sub).getLsbD j.val :=
        funext eq
      rw [same]
      exact ((wordEquiv w).symm_apply_apply (words sub)).trans
        (congrArg words (Fin.ext global))
    rw [word,basisWords_toNat]
    rfl


/-- A compact request carries no basis factors or residue table. The
count is the total number of primes before the block slice. -/
def blockRecordTape (lower count width block deleted q : ℕ) : Input :=
  Input.ofList (putNat lower ++ putNat count ++ putNat width ++ putNat block ++ putNat deleted ++ putNat q)

def blockRecordScan : Code 7 :=
  .seq (unary 0 1) (.seq (unary 0 2) (.seq (unary 0 3) (.seq (unary 0 4) (.seq (unary 0 5) (unary 0 6)))))

private theorem blockRecordScan_correct (lower count width block deleted q pos : ℕ) :
    let t := blockRecordTape lower count width block deleted q
    let cap := (t.length+2)^2
    let h : 0 < cap := by positivity
    let u := blockRecordScan.run h t pos (fun _ => ⟨0,h⟩)
    (u 1).val = lower ∧ (u 2).val = count ∧ (u 3).val = width ∧ (u 4).val = block ∧
      (u 5).val = deleted ∧ (u 6).val = q := by
  let t := blockRecordTape lower count width block deleted q
  let cap := (t.length+2)^2
  have big : t.length+2 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  let h : 0 < cap := by omega
  let z : Fin 7 → Fin cap := fun _ => ⟨0,h⟩
  let a := (unary 0 1).run h t pos z
  let b := (unary 0 2).run h t pos a
  let c := (unary 0 3).run h t pos b
  let d := (unary 0 4).run h t pos c
  let e := (unary 0 5).run h t pos d
  let f := (unary 0 6).run h t pos e
  let h2 := putNat lower ++ putNat count
  let h3 := h2 ++ putNat width
  let h4 := h3 ++ putNat block
  let h5 := h4 ++ putNat deleted
  let tail := putNat deleted ++ putNat q
  have t1 : t = Input.ofList ([] ++ putNat lower ++ (putNat count ++ putNat width ++ putNat block ++ tail)) := by
    simp [t,blockRecordTape,tail,List.append_assoc]
  have t2 : t = Input.ofList (putNat lower ++ putNat count ++ (putNat width ++ putNat block ++ tail)) := by
    simp [t,blockRecordTape,tail,List.append_assoc]
  have t3 : t = Input.ofList (h2 ++ putNat width ++ (putNat block ++ tail)) := by
    simp [t,blockRecordTape,tail,h2,List.append_assoc]
  have t4 : t = Input.ofList (h3 ++ putNat block ++ tail) := by
    simp [t,blockRecordTape,tail,h3,h2,List.append_assoc]
  have t5 : t = Input.ofList (h4 ++ putNat deleted ++ putNat q) := rfl
  have t6 : t = Input.ofList (h5 ++ putNat q ++ []) := by simp [t,blockRecordTape,h5,h4,h3,h2]
  obtain ⟨a0,a1,_⟩ := unary_correct t pos (by omega) z 0 1 (by decide) [] _ lower t1 (by omega) rfl
  obtain ⟨b0,b2,bf⟩ := unary_correct t pos (by omega) a 0 2 (by decide) (putNat lower) _ count
    t2 (by omega) (by simpa only [List.length_nil,Nat.zero_add] using a0)
  obtain ⟨c0,c3,cf⟩ := unary_correct t pos (by omega) b 0 3 (by decide) h2 _ width
    t3 (by omega) (by simpa only [h2,List.length_append] using b0)
  obtain ⟨d0,d4,df⟩ := unary_correct t pos (by omega) c 0 4 (by decide) h3 _ block
    t4 (by omega) (by simpa only [h3,List.length_append] using c0)
  obtain ⟨e0,e5,ef⟩ := unary_correct t pos (by omega) d 0 5 (by decide) h4 _ deleted
    t5 (by omega) (by simpa only [h4,List.length_append] using d0)
  obtain ⟨_,f6,ff⟩ := unary_correct t pos (by omega) e 0 6 (by decide) h5 [] q
    t6 (by omega) (by simpa only [h5,List.length_append] using e0)
  change (f 1).val = lower ∧ (f 2).val = count ∧ (f 3).val = width ∧ (f 4).val = block ∧
    (f 5).val = deleted ∧ (f 6).val = q
  exact ⟨(congrArg Fin.val ((ff 1 (by decide) (by decide)).trans ((ef 1 (by decide) (by decide)).trans
    ((df 1 (by decide) (by decide)).trans ((cf 1 (by decide) (by decide)).trans (bf 1 (by decide) (by decide))))))).trans a1,
    (congrArg Fin.val ((ff 2 (by decide) (by decide)).trans ((ef 2 (by decide) (by decide)).trans
    ((df 2 (by decide) (by decide)).trans (cf 2 (by decide) (by decide)))))).trans b2,
    (congrArg Fin.val ((ff 3 (by decide) (by decide)).trans ((ef 3 (by decide) (by decide)).trans
    (df 3 (by decide) (by decide))))).trans c3,
    (congrArg Fin.val ((ff 4 (by decide) (by decide)).trans (ef 4 (by decide) (by decide)))).trans d4,
    (congrArg Fin.val (ff 5 (by decide) (by decide))).trans e5,f6⟩

def recordPoolLength : Expr 7 := .arith .add (.arith .add (.reg 1) (.reg 2)) (.const 2)

def recordSliceLength : Expr 7 := .arith .add (.arith .add (.reg 3) (.reg 4)) (.const 2)

def fieldPrefix : Transducer :=
  ⟨.counter ⟨6,1,.seq blockRecordScan (.set 0 recordPoolLength)⟩,
    .counter ⟨0,1,.set 0 (.bit .position)⟩⟩

def fieldSelection : Transducer :=
  ⟨.counter ⟨6,1,.seq blockRecordScan (.set 0 recordSliceLength)⟩,
    .counter ⟨6,1,.seq blockRecordScan
      (.set 0 (.bit (.arith .add recordPoolLength .position)))⟩⟩

private theorem recordShape (lower count width block deleted q pos : ℕ) :
    let t := blockRecordTape lower count width block deleted q
    let cap := (t.length+2)^2
    let h : 0 < cap := by positivity
    let u := blockRecordScan.run h t pos (fun _ => ⟨0,h⟩)
    (recordPoolLength.eval h t pos u).val = lower+count+2 ∧
      (recordSliceLength.eval h t pos u).val = width+block+2 := by
  let t := blockRecordTape lower count width block deleted q
  let cap := (t.length+2)^2
  have length : t.length = lower+count+width+block+deleted+q+6 := by
    dsimp only [t,blockRecordTape,Input.ofList]
    simp [putNat]
    omega
  have big : t.length+2 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  let h : 0 < cap := by positivity
  let u := blockRecordScan.run h t pos (fun _ => ⟨0,h⟩)
  obtain ⟨a,b,c,d,_,_⟩ := blockRecordScan_correct lower count width block deleted q pos
  change (((u 1).val+(u 2).val)%cap+2%cap)%cap = _ ∧
    (((u 3).val+(u 4).val)%cap+2%cap)%cap = _
  rw [show (u 1).val = lower from a,show (u 2).val = count from b,
    show (u 3).val = width from c,show (u 4).val = block from d,
    Nat.mod_eq_of_lt (show 2 < cap by omega),
    Nat.mod_eq_of_lt (show lower+count < cap by omega),
    Nat.mod_eq_of_lt (show width+block < cap by omega),
    Nat.mod_eq_of_lt (show lower+count+2 < cap by omega),
    Nat.mod_eq_of_lt (show width+block+2 < cap by omega)]
  exact ⟨rfl,rfl⟩

theorem recordFields_output (lower count width block deleted q : ℕ) :
    let t := blockRecordTape lower count width block deleted q
    fieldPrefix.output t = poolHeader lower count ∧
      fieldSelection.output t = Input.ofList (putNat width ++ putNat block) := by
  let t := blockRecordTape lower count width block deleted q
  let front := poolHeader lower count
  let sel := Input.ofList (putNat width ++ putNat block)
  let tail := Input.ofList (putNat deleted ++ putNat q)
  have eq : t = front.append (sel.append tail) := by
    simp [t,front,sel,tail,blockRecordTape,poolHeader,Input.append_ofList,List.append_assoc]
  have flen : front.length = lower+count+2 := by simp [front,poolHeader,putNat,Input.ofList]; omega
  have slen : sel.length = width+block+2 := by simp [sel,putNat,Input.ofList]; omega
  have aLen : (fieldPrefix.output t).length = front.length :=
    (recordShape lower count width block deleted q 0).1.trans flen.symm
  have bLen : (fieldSelection.output t).length = sel.length :=
    (recordShape lower count width block deleted q 0).2.trans slen.symm
  let cap := (t.length+2)^2
  have large : t.length+2 < cap := by dsimp [cap]; rw [pow_two]; nlinarith
  have positive : 0 < cap := by omega
  have total : t.length = front.length+(sel.length+tail.length) := by rw [eq]; rfl
  refine ⟨Input.eq_of_read aLen ?_,Input.eq_of_read bLen ?_⟩
  · intro i
    by_cases hi : i < front.length
    · have inside : i < (fieldPrefix.output t).length := by rwa [aLen]
      rw [Input.read,dite_eq_left inside]
      change ((t.read (i%cap)).toNat%cap).testBit 0 = _
      rw [Nat.mod_eq_of_lt (show i < cap by omega),eq,Input.read_append,ite_eq_left hi]
      cases front.read i <;> simp [Nat.mod_eq_of_lt (show 1 < cap by omega)]
    · rw [Input.read,dite_eq_right (by rwa [aLen]),Input.read,dite_eq_right hi]
  · intro i
    by_cases hi : i < sel.length
    · have inside : i < (fieldSelection.output t).length := by rwa [bLen]
      rw [Input.read,dite_eq_left inside]
      let u := blockRecordScan.run positive t i (fun _ => ⟨0,positive⟩)
      change ((t.read (((recordPoolLength.eval positive t i u).val+i%cap)%cap)).toNat%cap).testBit 0 = _
      have pre : (recordPoolLength.eval positive t i u).val = front.length :=
        (recordShape lower count width block deleted q i).1.trans flen.symm
      rw [pre,Nat.mod_eq_of_lt (show i < cap by omega),
        Nat.mod_eq_of_lt (show front.length+i < cap by omega),
        eq,Input.read_append,ite_eq_right (by omega),Nat.add_sub_cancel_left,
        Input.read_append,ite_eq_left hi]
      cases sel.read i <;> simp [Nat.mod_eq_of_lt (show 1 < cap by omega)]
    · rw [Input.read,dite_eq_right (by rwa [bLen]),Input.read,dite_eq_right hi]

def prepareRecord : Transducer := (generatedBasisTape.comp fieldPrefix).append fieldSelection

theorem prepareRecord_output (lower blocks width : ℕ) (block : Fin blocks) (deleted q : ℕ) :
    prepareRecord.output (blockRecordTape lower (blocks*width) width block.val deleted q) =
      preparedBlock lower blocks width block := by
  rw [prepareRecord,Transducer.append_output,Transducer.comp_output,
    (recordFields_output lower (blocks*width) width block.val deleted q).1,
    (recordFields_output lower (blocks*width) width block.val deleted q).2]
  rfl

def recordedDeleted : Query := .counter ⟨6,1,.seq blockRecordScan (.set 0 (.reg 5))⟩

def recordedModulus : Query := .counter ⟨6,1,.seq blockRecordScan (.set 0 (.reg 6))⟩

def recordedAddress : Query :=
  let expanded := blockSlice.comp prepareRecord
  let one : Query := .counter ⟨0,1,.set 0 (.const 1)⟩
  let two : Query := .counter ⟨0,1,.set 0 (.const 2)⟩
  let base : Query := .arithAt .add expanded.lengthQuery two
  let stride : Query := .arithAt .add (.arithAt .mul base base) one
  .arithAt .add (.arithAt .mul recordedDeleted stride) recordedModulus

def recordedBlockResidue : Query :=
  .reindex (.pullback blockResidue prepareRecord.lengthQuery prepareRecord.bitQuery) recordedAddress

theorem recordedBlockResidue_eval (lower blocks width : ℕ) (block : Fin blocks)
    (deleted q : ℕ) (valid : deleted ≤ width) (qpos : 0 < q)
    (qFit : q ≤ primePoolBound lower (blocks*width)) :
    recordedBlockResidue.eval (blockRecordTape lower (blocks*width) width block.val deleted q) 0 =
      (∏ i : Fin width, if i.val = deleted then 1 else auxiliaryBlock lower blocks width block i)%q := by
  let t := blockRecordTape lower (blocks*width) width block.val deleted q
  let p := preparedBlock lower blocks width block
  let l := (blockSlice.output (prepareRecord.output t)).length
  have large : 2 < (t.length+2)^2 := by rw [pow_two]; nlinarith
  have sel : recordedDeleted.eval t 0 = deleted :=
    (blockRecordScan_correct lower (blocks*width) width block.val deleted q 0).2.2.2.2.1
  have mod : recordedModulus.eval t 0 = q :=
    (blockRecordScan_correct lower (blocks*width) width block.val deleted q 0).2.2.2.2.2
  have address : recordedAddress.eval t 0 = blockResiduePosition p deleted q := by
    change recordedDeleted.eval t 0*((l+2%(t.length+2)^2)*(l+2%(t.length+2)^2)+1%(t.length+2)^2)+
      recordedModulus.eval t 0 = _
    rw [sel,mod,Nat.mod_eq_of_lt large,Nat.mod_eq_of_lt (show 1 < (t.length+2)^2 by omega)]
    unfold l
    rw [prepareRecord_output]
    simp only [blockResiduePosition,productResiduePosition,auxiliaryBound,p,pow_two]
  change blockResidue.eval (prepareRecord.output t) (recordedAddress.eval t 0) = _
  rw [address,show prepareRecord.output t = p from prepareRecord_output lower blocks width block deleted q]
  exact preparedBlock_eval lower blocks width block deleted q valid qpos qFit

theorem recordedBlockResidue_workspace :
    ∃ C : ℕ, ∀ n, recordedBlockResidue.workspaceBits n ≤ C*Nat.clog 2 (n+2) :=
  ⟨_, recordedBlockResidue.workspaceBits_le⟩

end DepthReduction.Uniform.ShorProductCoefficientSlice

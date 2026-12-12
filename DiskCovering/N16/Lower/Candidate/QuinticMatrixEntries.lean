module

public import DiskCovering.N16.Lower.Candidate.QuinticMatrixWordsCheck
meta import DiskCovering.N16.Lower.Candidate.QuinticMatrixWordsCheck

@[expose] public section

namespace DiskCovering.N16.Lower.Candidate.QuinticState

open DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding

def blockCount : Nat := 4368

def matrixWord (b : Fin blockCount) (i j : Fin 11) : Int :=
  (fastBlock b.val)[i.val * 11 + j.val]!

def matrixAt (b : Fin blockCount) : Matrix (Fin 11) (Fin 11) ℚ :=
  fun i j => (matrixWord b i j : ℚ)

end DiskCovering.N16.Lower.Candidate.QuinticState

/-! Relate each decoded matrix entry to the corresponding fast block.
The copying loop preserves the original bounded row and column indices. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticMatrixEntries

open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding
open DiskCovering.N16.Lower.Candidate.QuinticState

def copyLoop (b : Nat) (block : Array Int) (k : Nat) (acc : Array Int) : Array Int :=
  if hk : k < 121 then
    copyLoop b block (k+1) (acc.set! (b*121+k) block[k]!)
  else acc
  termination_by 121-k

def matrixLoop (b : Nat) (acc : Array Int) : Array Int :=
  if hb : b < 4368 then
    matrixLoop (b+1) (copyLoop b (fastBlock b) 0 acc)
  else acc
  termination_by 4368-b

theorem fastCopy_eq (b : Nat) (block : Array Int) (k : Nat)
    (acc : Array Int) (hk : k ≤ 121) :
    fastMatrixWords.loop.copy b block k acc = copyLoop b block k acc := by
  have aux : ∀ r, k+r = 121 →
      fastMatrixWords.loop.copy b block k acc = copyLoop b block k acc := by
    intro r
    induction r generalizing k acc with
    | zero =>
        intro hkr
        have hk' : k = 121 := by omega
        subst k
        simp [fastMatrixWords.loop.copy, copyLoop]
    | succ r ih =>
        intro hkr
        have hklt : k < 121 := by omega
        rw [fastMatrixWords.loop.copy, dite_eq_left hklt, copyLoop, dite_eq_left hklt]
        exact ih (k+1) (acc.set! (b*121+k) block[k]!) (by omega) (by omega)
  exact aux (121-k) (by omega)

theorem fastMatrixLoop_eq (b : Nat) (acc : Array Int) (hb : b ≤ 4368) :
    fastMatrixWords.loop b acc = matrixLoop b acc := by
  have aux : ∀ r, b+r = 4368 →
      fastMatrixWords.loop b acc = matrixLoop b acc := by
    intro r
    induction r generalizing b acc with
    | zero =>
        intro hbr
        have hb' : b = 4368 := by omega
        subst b
        simp [fastMatrixWords.loop, matrixLoop]
    | succ r ih =>
        intro hbr
        have hblt : b < 4368 := by omega
        rw [fastMatrixWords.loop, dite_eq_left hblt]
        dsimp
        rw [fastCopy_eq b (fastBlock b) 0 acc (by decide)]
        rw [matrixLoop, dite_eq_left hblt]
        exact ih (b+1) (copyLoop b (fastBlock b) 0 acc) (by omega) (by omega)
  exact aux (4368-b) (by omega)

theorem copyLoop_size (b : Nat) (block : Array Int) (k : Nat)
    (acc : Array Int) (hk : k ≤ 121) :
    (copyLoop b block k acc).size = acc.size := by
  have aux : ∀ r, k+r = 121 →
      (copyLoop b block k acc).size = acc.size := by
    intro r
    induction r generalizing k acc with
    | zero =>
        intro hkr
        have hk' : k = 121 := by omega
        subst k
        simp [copyLoop]
    | succ r ih =>
        intro hkr
        have hklt : k < 121 := by omega
        rw [copyLoop, dite_eq_left hklt, ih (k+1)
          (acc.set! (b*121+k) block[k]!) (by omega) (by omega)]
        exact Array.size_set! _ _ _
  exact aux (121-k) (by omega)

theorem copyLoop_preserve_same (b : Nat) (block : Array Int) (t : Nat)
    (acc : Array Int) (k : Nat) (ht : t ≤ 121) (hkt : k < t)
    (hidx : b*121+k < acc.size) :
    (copyLoop b block t acc)[b*121+k]! = acc[b*121+k]! := by
  have aux : ∀ r, t+r = 121 →
      (copyLoop b block t acc)[b*121+k]! = acc[b*121+k]! := by
    intro r
    induction r generalizing t acc with
    | zero =>
        intro htr
        have ht' : t = 121 := by omega
        subst t
        simp [copyLoop]
    | succ r ih =>
        intro htr
        have htlt : t < 121 := by omega
        rw [copyLoop, dite_eq_left htlt]
        let acc' := acc.set! (b*121+t) block[t]!
        have hsize : acc'.size = acc.size := by
          dsimp [acc']
          exact Array.size_set! _ _ _
        have hidx' : b*121+k < acc'.size := by simpa [hsize] using hidx
        have hnext := ih (t+1) acc' (by omega) (by omega) hidx' (by omega)
        change (copyLoop b block (t+1) acc')[b*121+k]! = _
        rw [hnext]
        have hne : b*121+t ≠ b*121+k := by omega
        have hget := Array.getElem!_set!_ne acc (b*121+t)
          (b*121+k) block[t]! hne
        simpa [acc'] using hget
  exact aux (121-t) (by omega)

theorem copyLoop_preserve_other (b q : Nat) (block : Array Int) (t : Nat)
    (acc : Array Int) (k : Nat) (ht : t ≤ 121) (hbq : b ≠ q)
    (hk : k < 121) (hidx : q*121+k < acc.size) :
    (copyLoop b block t acc)[q*121+k]! = acc[q*121+k]! := by
  have aux : ∀ r, t+r = 121 →
      (copyLoop b block t acc)[q*121+k]! = acc[q*121+k]! := by
    intro r
    induction r generalizing t acc with
    | zero =>
        intro htr
        have ht' : t = 121 := by omega
        subst t
        simp [copyLoop]
    | succ r ih =>
        intro htr
        have htlt : t < 121 := by omega
        rw [copyLoop, dite_eq_left htlt]
        let acc' := acc.set! (b*121+t) block[t]!
        have hsize : acc'.size = acc.size := by
          dsimp [acc']
          exact Array.size_set! _ _ _
        have hidx' : q*121+k < acc'.size := by simpa [hsize] using hidx
        have hnext := ih (t+1) acc' (by omega) hidx' (by omega)
        change (copyLoop b block (t+1) acc')[q*121+k]! = _
        rw [hnext]
        have hne : b*121+t ≠ q*121+k := by
          rcases Nat.lt_or_gt_of_ne hbq with hb_lt | hq_lt <;> omega
        have hget := Array.getElem!_set!_ne acc (b*121+t)
          (q*121+k) block[t]! hne
        simpa [acc'] using hget
  exact aux (121-t) (by omega)

theorem copyLoop_same (b : Nat) (block : Array Int) (t : Nat)
    (acc : Array Int) (k : Nat) (ht : t ≤ k) (hk : k < 121)
    (hidx : b*121+k < acc.size) :
    (copyLoop b block t acc)[b*121+k]! = block[k]! := by
  have aux : ∀ r, t+r = 121 →
      (copyLoop b block t acc)[b*121+k]! = block[k]! := by
    intro r
    induction r generalizing t acc with
    | zero =>
        intro htr
        have ht' : t = 121 := by omega
        subst t
        omega
    | succ r ih =>
        intro htr
        have htlt : t < 121 := by omega
        rw [copyLoop, dite_eq_left htlt]
        let acc' := acc.set! (b*121+t) block[t]!
        have hsize : acc'.size = acc.size := by
          dsimp [acc']
          exact Array.size_set! _ _ _
        have hidx' : b*121+k < acc'.size := by simpa [hsize] using hidx
        by_cases htk : t = k
        · subst k
          have hpres := copyLoop_preserve_same b block (t+1) acc' t
            (by omega) (by omega) hidx'
          change (copyLoop b block (t+1) acc')[b*121+t]! = _
          rw [hpres]
          have hget := Array.getElem!_set!_self acc (b*121+t)
            block[t]! (by omega)
          simpa [acc'] using hget
        · have hnext := ih (t+1) acc' (by omega) hidx' (by omega)
          change (copyLoop b block (t+1) acc')[b*121+k]! = _
          rw [hnext]
  exact aux (121-t) (by omega)

theorem matrixLoop_preserve (b q : Nat) (acc : Array Int) (k : Nat)
    (hb : b ≤ 4368) (hbq : q < b) (_hq : q < 4368) (hk : k < 121)
    (hidx : q*121+k < acc.size) :
    (matrixLoop b acc)[q*121+k]! = acc[q*121+k]! := by
  have aux : ∀ r, b+r = 4368 →
      (matrixLoop b acc)[q*121+k]! = acc[q*121+k]! := by
    intro r
    induction r generalizing b acc with
    | zero =>
        intro hbr
        have hb' : b = 4368 := by omega
        subst b
        simp [matrixLoop]
    | succ r ih =>
        intro hbr
        have hblt : b < 4368 := by omega
        rw [matrixLoop, dite_eq_left hblt]
        let acc' := copyLoop b (fastBlock b) 0 acc
        have hsize : acc'.size = acc.size := by
          dsimp [acc']
          exact copyLoop_size b (fastBlock b) 0 acc (by decide)
        have hidx' : q*121+k < acc'.size := by simpa [hsize] using hidx
        have hnext := ih (b+1) acc' (by omega) (by omega) hidx' (by omega)
        change (matrixLoop (b+1) acc')[q*121+k]! = _
        rw [hnext]
        have hcopy := copyLoop_preserve_other b q (fastBlock b) 0 acc k
          (by decide) (by omega) hk hidx
        simpa [acc'] using hcopy
  exact aux (4368-b) (by omega)

def matrixInitial : Array Int := Array.replicate (4368*121) 0
def matrixResult : Array Int := matrixLoop 0 matrixInitial

theorem matrixResult_eq :
    matrixResult = matrixLoop 0 matrixInitial := by
  rfl

theorem matrixLoop_entry_from (q : Fin 4368) (k : Fin 121) (r b : Nat)
    (acc : Array Int) (hbr : b+r = q.val)
    (hidx : q.val*121+k.val < acc.size) :
    (matrixLoop b acc)[q.val*121+k.val]! = (fastBlock q.val)[k.val]! := by
  induction r generalizing b acc with
  | zero =>
      have hsame : b = q.val := by omega
      subst b
      have hqlt : q.val < 4368 := q.isLt
      rw [matrixLoop, dite_eq_left hqlt]
      let acc' := copyLoop q.val (fastBlock q.val) 0 acc
      have hsize : acc'.size = acc.size := by
        dsimp [acc']
        exact copyLoop_size q.val (fastBlock q.val) 0 acc (by decide)
      have hidx' : q.val*121+k.val < acc'.size := by simpa [hsize] using hidx
      have hpres := matrixLoop_preserve (q.val+1) q acc' k.val
        (by omega) (by omega) q.isLt k.isLt hidx'
      have hcopy := copyLoop_same q.val (fastBlock q.val) 0 acc k.val
        (by omega) k.isLt hidx
      change (matrixLoop (q.val+1) acc')[q.val*121+k.val]! = _
      rw [hpres]
      simpa [acc'] using hcopy
  | succ r ih =>
      have hblt : b < q.val := by omega
      rw [matrixLoop, dite_eq_left (by omega)]
      let acc' := copyLoop b (fastBlock b) 0 acc
      have hsize : acc'.size = acc.size := by
        dsimp [acc']
        exact copyLoop_size b (fastBlock b) 0 acc (by decide)
      have hidx' : q.val*121+k.val < acc'.size := by simpa [hsize] using hidx
      have hnext := ih (b+1) acc' (by omega) hidx'
      change (matrixLoop (b+1) acc')[q.val*121+k.val]! = _
      exact hnext

theorem matrixLoop_entry (q : Fin 4368) (k : Fin 121) :
    matrixResult[q.val*121+k.val]! = (fastBlock q.val)[k.val]! := by
  have hidx0 : q.val*121+k.val < matrixInitial.size := by
    simp [matrixInitial]
    omega
  have hbr0 : 0 + q.val = q.val := by omega
  have haux := matrixLoop_entry_from q k q.val 0
    matrixInitial hbr0 hidx0
  have hget := congrArg (fun a : Array Int =>
      a[q.val*121+k.val]!) matrixResult_eq
  exact hget.trans haux

theorem fastMatrixWords_entry (q : Fin 4368) (k : Fin 121) :
    fastMatrixWords[q.val*121+k.val]! = (fastBlock q.val)[k.val]! := by
  unfold fastMatrixWords
  dsimp
  rw [fastMatrixLoop_eq 0 _ (by decide)]
  exact matrixLoop_entry q k

theorem matrixAt_fastBlock (b : Fin 4368) (i j : Fin 11) :
    matrixAt b i j =
      ((fastBlock b.val)[i.val*11+j.val]! : ℚ) := rfl

theorem fastMatrixWordsNative_entry (b : Fin 4368) (i j : Fin 11) :
    (DiskCovering.N16.Lower.NativeKernel.fastMatrixWordsNative DiskCovering.N16.Lower.Candidate.QuinticData.words)[
      b.val * 121 + (i.val * 11 + j.val)]! = matrixWord b i j := by
  rw [fastMatrixWordsNative_eq]
  exact fastMatrixWords_entry b ⟨i.val * 11 + j.val, by omega⟩

end DiskCovering.N16.Lower.Candidate.QuinticMatrixEntries

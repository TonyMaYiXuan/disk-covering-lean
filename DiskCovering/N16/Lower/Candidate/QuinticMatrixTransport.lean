module

public import DiskCovering.N16.Lower.Candidate.QuinticMatrixSemanticBinding
meta import DiskCovering.N16.Lower.Candidate.QuinticMatrixSemanticBinding

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticMatrixTransport

open DiskCovering.N16.Root

open scoped BigOperators Matrix
open Exact.Matrix.FiniteMatrixCertificate
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding
open DiskCovering.N16.Lower.Candidate.QuinticMatrixSemanticBinding
open DiskCovering.N16.Lower.Candidate.QuinticIndexedFourier

abbrev BlockIndex := Fin 4368
abbrev ModeIndex := Fin 2278

def modeTerm (b : BlockIndex) (m k : Nat) : Int :=
  if hm : m < 2278 then
    foldSum (modeContributions b ⟨m, hm⟩) k
  else 0

def modeLoop (b : BlockIndex) (m : Nat) (acc : Array Int) : Array Int :=
  if hm : m < 2278 then
    modeLoop b (m+1) (addMode b.val m acc)
  else acc
  termination_by 2278-m

def diagLoop (i : Nat) (acc : Array Int) : Array Int :=
  if hi : i < 11 then
    let k := i*11+i
    diagLoop (i+1) (acc.set! k (acc[k]! - 10000000000000))
  else acc
  termination_by 11-i

private theorem sum_range_succ_first (f : Nat → Int) (r : Nat) :
    (∑ t ∈ Finset.range (r+1), f t) =
      f 0 + ∑ t ∈ Finset.range r, f (t+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [show r+1+1 = (r+1)+1 by rfl, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      ac_rfl

theorem modeLoop_entry (b : BlockIndex) (m : Nat) (acc : Array Int)
    (hm : m ≤ 2278) (hacc : 121 ≤ acc.size) (k : Nat) (hk : k < acc.size) :
    (modeLoop b m acc)[k]! =
      acc[k]! + ∑ t ∈ Finset.range (2278-m), modeTerm b (m+t) k := by
  have aux : ∀ r, m+r = 2278 →
      (modeLoop b m acc)[k]! =
        acc[k]! + ∑ t ∈ Finset.range r, modeTerm b (m+t) k := by
    intro r
    induction r generalizing m acc with
    | zero =>
        intro hmr
        have hm' : m = 2278 := by omega
        subst m
        simp [modeLoop, modeTerm]
    | succ r ih =>
        intro hmr
        have hmlt : m < 2278 := by omega
        rw [modeLoop, dite_eq_left hmlt]
        have hsize : (addMode b.val m acc).size = acc.size := by
          exact addMode_size b ⟨m, hmlt⟩ acc
        have hk' : k < (addMode b.val m acc).size := by simpa [hsize] using hk
        have hacc' : 121 ≤ (addMode b.val m acc).size := by simpa [hsize] using hacc
        have hadd := addMode_entry b ⟨m, hmlt⟩ acc hacc k hk
        have hnext := ih (m+1) (addMode b.val m acc) (by omega) hacc' hk' (by omega)
        rw [hnext, hadd]
        have hsum :
            ∑ t ∈ Finset.range (r+1), modeTerm b (m+t) k =
              modeTerm b m k +
                ∑ t ∈ Finset.range r, modeTerm b (m+1+t) k := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (sum_range_succ_first (fun t => modeTerm b (m+t) k) r)
        rw [hsum]
        have hterm : modeTerm b m k =
            foldSum (modeContributions b ⟨m, hmlt⟩) k := by
          simp [modeTerm, hmlt]
        rw [hterm]
        ring
  have hmr : m + (2278-m) = 2278 := by omega
  exact aux (2278-m) hmr

theorem modeLoop_zero_entry (b : BlockIndex) (k : Nat) (hk : k < 121) :
    (modeLoop b 0 (Array.replicate 121 0))[k]! =
      ∑ m : ModeIndex, foldSum (modeContributions b m) k := by
  have h := modeLoop_entry b 0 (Array.replicate 121 0)
    (by decide) (by simp) k hk
  have h' :
      (modeLoop b 0 (Array.replicate 121 0))[k]! =
        (0 : Int) + ∑ t ∈ Finset.range 2278, modeTerm b t k := by
    simpa [hk] using h
  calc
    _ = ∑ t ∈ Finset.range 2278, modeTerm b t k := by
      simpa using h'
    _ = ∑ m : ModeIndex, foldSum (modeContributions b m) k := by
      simpa [modeTerm] using
        (Fin.sum_univ_eq_sum_range (fun n : Nat => modeTerm b n k) 2278).symm

private theorem foldSum_append (xs ys : List (Nat × Int)) (k : Nat) :
    foldSum (xs ++ ys) k = foldSum xs k + foldSum ys k := by
  induction xs with
  | nil => simp [foldSum]
  | cons x xs ih =>
      simp only [List.cons_append, foldSum]
      rw [ih]
      ring

private theorem foldSum_map_range (n : Nat) (f : Nat → Nat × Int) (k : Nat) :
    foldSum ((List.range n).map f) k =
      ∑ i ∈ Finset.range n, if (f i).1 = k then (f i).2 else 0 := by
  induction n with
  | zero => simp [foldSum]
  | succ n ih =>
      rw [List.range_succ, List.map_append, foldSum_append, ih,
        Finset.sum_range_succ]
      simp [foldSum]

private theorem foldSum_flatMap_range (n : Nat)
    (f : Nat → List (Nat × Int)) (k : Nat) :
    foldSum ((List.range n).flatMap f) k =
      ∑ i ∈ Finset.range n, foldSum (f i) k := by
  induction n with
  | zero => simp [foldSum]
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, foldSum_append, ih,
        Finset.sum_range_succ]
      simp [List.flatMap]

theorem modeContributions_foldSum (b : BlockIndex) (m : ModeIndex) (k : Nat) :
    foldSum (modeContributions b m) k =
      ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11,
        if i*11+j = k then
          fastCoefficient b.val m.val * fastFrequency m.val (i+1) *
            fastFrequency m.val (j+1)
        else 0 := by
  unfold modeContributions
  rw [foldSum_flatMap_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [foldSum_map_range]

theorem modeContributions_entry (b : BlockIndex) (m : ModeIndex)
    (i j : Fin 11) :
    foldSum (modeContributions b m) (i.val*11+j.val) =
      fastCoefficient b.val m.val * fastFrequency m.val (i.val+1) *
        fastFrequency m.val (j.val+1) := by
  rw [modeContributions_foldSum]
  have hinner (a : Nat) (haMem : a ∈ Finset.range 11) :
      (∑ c ∈ Finset.range 11,
        if a*11+c = i.val*11+j.val then
          fastCoefficient b.val m.val * fastFrequency m.val (a+1) *
            fastFrequency m.val (c+1)
        else 0) =
        if a = i.val then
          fastCoefficient b.val m.val * fastFrequency m.val (i.val+1) *
            fastFrequency m.val (j.val+1)
        else 0 := by
    have ha : a < 11 := Finset.mem_range.mp haMem
    by_cases hai : a = i.val
    · subst a
      have hrewrite :
          (∑ c ∈ Finset.range 11,
            if i.val*11+c = i.val*11+j.val then
              fastCoefficient b.val m.val * fastFrequency m.val (i.val+1) *
                fastFrequency m.val (c+1)
            else 0) =
            ∑ c ∈ Finset.range 11,
              if c = j.val then
                fastCoefficient b.val m.val * fastFrequency m.val (i.val+1) *
                  fastFrequency m.val (c+1)
              else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        simp only [Nat.add_left_cancel_iff]
      rw [hrewrite]
      simp [j.isLt]
    · simp only [ite_eq_right hai]
      apply Finset.sum_eq_zero
      intro c hcMem
      have hc : c < 11 := Finset.mem_range.mp hcMem
      have hne : a*11+c ≠ i.val*11+j.val := by omega
      simp [hne]
  calc
    _ = ∑ a ∈ Finset.range 11,
        if a = i.val then
          fastCoefficient b.val m.val * fastFrequency m.val (i.val+1) *
            fastFrequency m.val (j.val+1)
        else 0 := by
      apply Finset.sum_congr rfl
      intro a haMem
      exact hinner a haMem
    _ = _ := by simp [i.isLt]

theorem fastBlock_loop_eq (b : BlockIndex) (m : Nat) (acc : Array Int)
    (hm : m ≤ 2278) :
    fastBlock.loop b.val m acc = modeLoop b m acc := by
  have aux : ∀ r, m+r = 2278 →
      fastBlock.loop b.val m acc = modeLoop b m acc := by
    intro r
    induction r generalizing m acc with
    | zero =>
        intro hmr
        have hm' : m = 2278 := by omega
        subst m
        simp [fastBlock.loop, modeLoop]
    | succ r ih =>
        intro hmr
        have hmlt : m < 2278 := by omega
        rw [fastBlock.loop, dite_eq_left hmlt, modeLoop, dite_eq_left hmlt]
        exact ih (m+1) (addMode b.val m acc) (by omega) (by omega)
  exact aux (2278-m) (by omega)

theorem fastBlock_diag_eq (i : Nat) (acc : Array Int) (hi : i ≤ 11) :
    fastBlock.diag i acc = diagLoop i acc := by
  have aux : ∀ r, i+r = 11 →
      fastBlock.diag i acc = diagLoop i acc := by
    intro r
    induction r generalizing i acc with
    | zero =>
        intro hir
        have hi' : i = 11 := by omega
        subst i
        simp [fastBlock.diag, diagLoop]
    | succ r ih =>
        intro hir
        have hilt : i < 11 := by omega
        rw [fastBlock.diag, dite_eq_left hilt, diagLoop, dite_eq_left hilt]
        exact ih (i+1) (acc.set! (i*11+i)
          (acc[i*11+i]! - 10000000000000)) (by omega) (by omega)
  exact aux (11-i) (by omega)

theorem fastBlock_eq_spec (b : BlockIndex) :
    fastBlock b.val = diagLoop 0 (modeLoop b 0 (Array.replicate 121 0)) := by
  unfold fastBlock
  dsimp
  rw [fastBlock_diag_eq 0 _ (by decide), fastBlock_loop_eq b 0 _ (by decide)]

theorem modeLoop_size (b : BlockIndex) (m : Nat) (acc : Array Int)
    (hm : m ≤ 2278) : (modeLoop b m acc).size = acc.size := by
  have aux : ∀ r, m+r = 2278 →
      (modeLoop b m acc).size = acc.size := by
    intro r
    induction r generalizing m acc with
    | zero =>
        intro hmr
        have hm' : m = 2278 := by omega
        subst m
        simp [modeLoop]
    | succ r ih =>
        intro hmr
        have hmlt : m < 2278 := by omega
        rw [modeLoop, dite_eq_left hmlt]
        rw [ih (m+1) (addMode b.val m acc) (by omega) (by omega)]
        exact addMode_size b ⟨m, hmlt⟩ acc
  exact aux (2278-m) (by omega)

def diagTerm (k t : Nat) : Int :=
  if k = t*11+t then -10000000000000 else 0

private theorem diag_tail_zero (i k : Nat)
    (hki : k = i*11+i) :
    ∀ t ∈ Finset.range (11-(i+1)), diagTerm k (i+1+t) = 0 := by
  intro t ht
  have ht' : t < 11-(i+1) := Finset.mem_range.mp ht
  simp only [diagTerm]
  split
  · rename_i htk
    omega
  · rfl

theorem diagLoop_entry (i : Nat) (acc : Array Int) (hi : i ≤ 11)
    (hacc : 121 ≤ acc.size) (k : Nat) (hk : k < acc.size) :
    (diagLoop i acc)[k]! =
      acc[k]! + ∑ t ∈ Finset.range (11-i), diagTerm k (i+t) := by
  have aux : ∀ r, i+r = 11 →
      (diagLoop i acc)[k]! =
        acc[k]! + ∑ t ∈ Finset.range r, diagTerm k (i+t) := by
    intro r
    induction r generalizing i acc with
    | zero =>
        intro hir
        have hi' : i = 11 := by omega
        subst i
        simp [diagLoop]
    | succ r ih =>
        intro hir
        have hilt : i < 11 := by omega
        rw [diagLoop, dite_eq_left hilt]
        let acc' := acc.set! (i*11+i)
          (acc[i*11+i]! - 10000000000000)
        have hidx : i*11+i < acc.size := by omega
        have hsize : acc'.size = acc.size := by
          dsimp [acc']
          exact Array.size_set! _ _ _
        have hk' : k < acc'.size := by simpa [hsize] using hk
        have hacc' : 121 ≤ acc'.size := by simpa [hsize] using hacc
        have hnext := ih (i+1) acc' (by omega) hacc' hk' (by omega)
        change (diagLoop (i+1) acc')[k]! = _
        rw [hnext]
        have hsum :
            ∑ t ∈ Finset.range (r+1), diagTerm k (i+t) =
              diagTerm k i +
                ∑ t ∈ Finset.range r, diagTerm k (i+1+t) := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (sum_range_succ_first (fun t => diagTerm k (i+t)) r)
        rw [hsum]
        by_cases hki : k = i*11+i
        · have hget := Array.getElem!_set!_self acc (i*11+i)
            (acc[i*11+i]! - 10000000000000) hidx
          rw [show (acc')[k]! =
              acc[i*11+i]! - 10000000000000 by simpa [acc', hki] using hget]
          have htail := Finset.sum_eq_zero (diag_tail_zero i k hki)
          have hr : r = 11-(i+1) := by omega
          have htail' :
              ∑ t ∈ Finset.range r, diagTerm k (i+1+t) = 0 := by
            rw [hr]
            exact htail
          rw [htail']
          simp [diagTerm, hki]
          ring
        · have hget := Array.getElem!_set!_ne acc (i*11+i) k
            (acc[i*11+i]! - 10000000000000) (Ne.symm hki)
          rw [show (acc')[k]! = acc[k]! by simpa [acc'] using hget]
          simp [diagTerm, hki]
  exact aux (11-i) (by omega)

theorem fastBlock_entry (b : BlockIndex) (k : Nat) (hk : k < 121) :
    (fastBlock b.val)[k]! =
      (modeLoop b 0 (Array.replicate 121 0))[k]! +
        ∑ t ∈ Finset.range 11, diagTerm k (0+t) := by
  rw [fastBlock_eq_spec]
  have hsize := modeLoop_size b 0 (Array.replicate 121 0) (by decide)
  have hd := diagLoop_entry 0 (modeLoop b 0 (Array.replicate 121 0))
    (by decide) (by simp [hsize]) k (by simpa [hsize] using hk)
  simpa using hd

def diagSumCheck : Bool :=
  allFin (fun p : Fin 11 × Fin 11 =>
    decide ((∑ t ∈ Finset.range 11,
      diagTerm (p.1.val*11+p.2.val) (0+t)) =
      if p.1 = p.2 then -10000000000000 else 0))

theorem diagSumCheck_true : diagSumCheck = true := by
  native_decide

theorem diag_sum_entry (i j : Fin 11) :
    (∑ t ∈ Finset.range 11, diagTerm (i.val*11+j.val) (0+t)) =
      if i = j then -10000000000000 else 0 := by
  have h := (allFin_eq_true_iff
    (fun p : Fin 11 × Fin 11 =>
      decide ((∑ t ∈ Finset.range 11,
        diagTerm (p.1.val*11+p.2.val) (0+t)) =
        if p.1 = p.2 then -10000000000000 else 0))).mp
      (by simpa [diagSumCheck] using diagSumCheck_true) (i, j)
  simpa using h

theorem fastBlock_entry_spec (b : BlockIndex) (i j : Fin 11) :
    (fastBlock b.val)[i.val*11+j.val]! =
      (∑ m : ModeIndex,
        fastCoefficient b.val m.val * fastFrequency m.val (i.val+1) *
          fastFrequency m.val (j.val+1)) -
        if i = j then 10000000000000 else 0 := by
  have h := fastBlock_entry b (i.val*11+j.val) (by omega)
  have hm := modeLoop_zero_entry b (i.val*11+j.val) (by omega)
  rw [hm, diag_sum_entry i j] at h
  have hsum :
      (∑ m : ModeIndex, foldSum (modeContributions b m) (i.val*11+j.val)) =
        ∑ m : ModeIndex,
          fastCoefficient b.val m.val * fastFrequency m.val (i.val+1) *
            fastFrequency m.val (j.val+1) := by
    apply Finset.sum_congr rfl
    intro m hm
    exact modeContributions_entry b m i j
  rw [hsum] at h
  by_cases hij : i = j <;> simp [hij] at h ⊢ <;> linarith

end DiskCovering.N16.Lower.Candidate.QuinticMatrixTransport

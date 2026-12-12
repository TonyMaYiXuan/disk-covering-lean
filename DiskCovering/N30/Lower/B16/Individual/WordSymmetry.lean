module

public import DiskCovering.N30.Lower.B16.Individual.Rows
public import DiskCovering.Geometry.FiniteComplex.FiniteCircularWordCut

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Individual.WordSymmetry
open Geometry.Basic (length)
open Geometry.FiniteComplex.FiniteDirectedCycles

theorem prefix_all (w : List ℕ) : prefixSum w w.length=w.sum := by simp [prefixSum]

theorem prefix_mono (w : List ℕ) {i j : ℕ} (le : i≤j) : prefixSum w i≤prefixSum w j := by
  have h:=congrArg List.sum (List.take_append_drop i (w.take j))
  simp only [List.sum_append,List.take_take,min_eq_left le] at h
  change (w.take i).sum≤(w.take j).sum
  omega

theorem prefix_complement (w : List ℕ) (i : ℕ) :
    prefixSum w.reverse i + prefixSum w (w.length-i)=w.sum := by
  have h:=congrArg List.sum (List.take_append_drop (w.length-i) w)
  simpa only [prefixSum,List.take_reverse,List.sum_reverse,List.sum_append,add_comm] using h

theorem receiver_of_interval (w : List ℕ) {k p : ℕ} (hk : k<w.length)
    (lo : prefixSum w k≤p) (hi : p<prefixSum w (k+1)) : receiver w p=k := by
  let pred:=fun t : ℕ=>decide (prefixSum w (t+1)≤p)
  have initial (t : ℕ) (ht : t∈List.range k) : pred t=true :=
    decide_eq_true ((prefix_mono w (List.mem_range.mp ht)).trans lo)
  have next : ¬pred k=true := by simpa [pred] using hi
  let d:=w.length-k-1
  have split : List.range w.length=List.range k++k::((List.range d).map (fun j=>k+(j+1))) := by
    calc
      _=List.range (k+(d+1)) := congrArg List.range (by dsimp [d];omega)
      _=_ := by rw [List.range_add,List.range_succ_eq_map];simp
  change ((List.range w.length).takeWhile pred).length=k
  rw [split,List.takeWhile_append_of_pos initial,List.takeWhile_cons_of_neg next]
  simp

theorem locate (w : List ℕ) (p m : ℕ) (fits : p<prefixSum w m) :
    ∃ i<m,prefixSum w i≤p ∧ p<prefixSum w (i+1) := by
  induction m with
  | zero => simp [prefixSum] at fits
  | succ m ih =>
    by_cases before : p<prefixSum w m
    · obtain ⟨i,h,lo,hi⟩:=ih before
      exact ⟨i,by omega,lo,hi⟩
    · exact ⟨m,by omega,by omega,fits⟩

/-- Reversing the cycle reverses the order of its labelled anchor intervals,
even at repeated prefix sums caused by zero-width shells. -/
theorem reverse_receiver (w : List ℕ) (sum : w.sum=16) (j : Fin 16) :
    receiver w.reverse j.val < w.length ∧
    w.length-1-receiver w.reverse j.val=receiver w (reflectIndex j).val := by
  obtain ⟨k,short,lo,hi⟩:=locate w (reflectIndex j).val w.length
    (by rw [prefix_all,sum];exact (reflectIndex j).isLt)
  let i:=w.length-1-k
  have a:=prefix_complement w i
  have b:=prefix_complement w (i+1)
  have len₁ : w.length-i=k+1 := by dsimp [i];omega
  have len₂ : w.length-(i+1)=k := by dsimp [i];omega
  rw [len₁,sum] at a
  rw [len₂,sum] at b
  change prefixSum w k≤16-1-j.val at lo
  change 16-1-j.val<prefixSum w (k+1) at hi
  have lj:=j.isLt
  have ri : receiver w.reverse j.val=i := receiver_of_interval w.reverse
    (by simp only [List.length_reverse];dsimp [i];omega) (by omega) (by omega)
  have received : receiver w (reflectIndex j).val = k :=
    receiver_of_interval w short lo hi
  rw [ri, received]
  dsimp [i]
  omega

/-- The SSO edge starts at the vertex following the mirrored shell.
At the global seam both endpoint prefix sums are sixteen, hence they
represent the same owner modulo sixteen. -/
theorem reverse_support (w : List ℕ) (sum : w.sum=16) (i : Fin w.length) :
    -(Fin.ofNat 16 (prefixSum w.reverse (i.val + 1))) =
      Fin.ofNat 16 (prefixSum w ((reflectIndex (finRotate w.length i)).val + 1)) := by
  have h:=prefix_complement w (i.val+1)
  rw [sum] at h
  have hi:=i.isLt
  by_cases last : i.val+1=w.length
  · have a : prefixSum w.reverse (i.val+1)=16 := by
      rw [last,← List.length_reverse (as := w),prefix_all,List.sum_reverse,sum]
    have b : (reflectIndex (finRotate w.length i)).val+1=w.length := by
      dsimp only [reflectIndex];rw [finRotate_val,last,Nat.mod_self];omega
    rw [a,b,prefix_all,sum]
    decide
  · have small : i.val+1<w.length := by omega
    have eq : (reflectIndex (finRotate w.length i)).val+1=w.length-(i.val+1) := by
      dsimp only [reflectIndex];rw [finRotate_val,Nat.mod_eq_of_lt small];omega
    rw [eq]
    have e : Fin.ofNat 16 (prefixSum w.reverse (i.val + 1)) + Fin.ofNat 16 (prefixSum w (w.length - (i.val + 1)))=0 := by
      apply Fin.ext
      simp [Fin.val_add, h]
    calc
      _= -(Fin.ofNat 16 (prefixSum w.reverse (i.val + 1))) + 0 := by simp
      _=_ := by rw [←e];abel

end DiskCovering.N30.Lower.B16.Individual.WordSymmetry

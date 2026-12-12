module

public import DiskCovering.N28.Lower.B15.LeafNine
public import DiskCovering.N28.Lower.B15.LeafRings
public import DiskCovering.N28.Lower.Classification.AnnularCensus
meta import DiskCovering.N28.Lower.B15.LeafNine
meta import DiskCovering.N28.Lower.B15.LeafRings

@[expose] public section

namespace DiskCovering.N28.Lower.B15.LeafDomain
open Geometry.Basic (length)
open Classification.AnnularCensus DiskCovering.N28.Lower.Energy.Area.BandWords

/-- Distinguish the ten- and eleven-shell words even when a word starts with zero. -/
private def priceKey (w : List Nat) : Nat := 4^w.length + pack4 w

private def priceIndex := lookupIndex priceKey DiskCovering.N28.Lower.B15.LeafRings.keyGroups.flatten
private def nineIndex := lookupIndex id DiskCovering.N28.Lower.B15.AnnularFans.keyGroups.flatten

private def accept (k : Nat) (v : List Nat) : Bool :=
  if k=9 then present (keys := DiskCovering.N28.Lower.B15.AnnularFans.keyGroups.flatten) id nineIndex (appendDigits "nine_leaf_" v)
  else present (keys := DiskCovering.N28.Lower.B15.LeafRings.keyGroups.flatten) priceKey priceIndex v

private def slice (k bound d : Nat) :=
  (words digits (k-1) (15-d)).all fun tail =>
    let w := d::tail
    let m := selectMove w
    !(decide (w.count 0 ≤ bound ∧ w.count 3 ≤ 1)) ||
      (decide (m.turn < k) && accept k (m.word w))

private theorem slice9_0 : slice 9 0 0 = true := by native_decide
private theorem slice9_1 : slice 9 0 1 = true := by native_decide
private theorem slice9_2 : slice 9 0 2 = true := by native_decide
private theorem slice9_3 : slice 9 0 3 = true := by native_decide
private theorem all9 : ∀ d ∈ digits, slice 9 0 d = true := by
  intro d hd
  simp [digits] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact slice9_0
  · exact slice9_1
  · exact slice9_2
  · exact slice9_3

private theorem slice10_0 : slice 10 2 0 = true := by native_decide
private theorem slice10_1 : slice 10 2 1 = true := by native_decide
private theorem slice10_2 : slice 10 2 2 = true := by native_decide
private theorem slice10_3 : slice 10 2 3 = true := by native_decide
private theorem all10 : ∀ d ∈ digits, slice 10 2 d = true := by
  intro d hd
  simp [digits] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact slice10_0
  · exact slice10_1
  · exact slice10_2
  · exact slice10_3

private theorem slice11_0 : slice 11 5 0 = true := by native_decide
private theorem slice11_1 : slice 11 5 1 = true := by native_decide
private theorem slice11_2 : slice 11 5 2 = true := by native_decide
private theorem slice11_3 : slice 11 5 3 = true := by native_decide
private theorem all11 : ∀ d ∈ digits, slice 11 5 d = true := by
  intro d hd
  simp [digits] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact slice11_0
  · exact slice11_1
  · exact slice11_2
  · exact slice11_3

private theorem checked {w : List Nat} {k bound : Nat} (hk : 0<k) (hw : w.length=k) (sum : w.sum=15)
    (digitsOK : ∀ d∈w,d∈digits) (zero : w.count 0≤bound) (triple : w.count 3≤1)
    (pass : ∀ d∈digits,slice k bound d=true) :
    (selectMove w).turn < k ∧ accept k ((selectMove w).word w) = true := by
  cases w with
  | nil => simp at hw; omega
  | cons d w =>
    have len : w.length=k-1 := by simp only [List.length_cons] at hw; omega
    have mass : w.sum=15-d := by simp only [List.sum_cons] at sum; omega
    have raw := complete digits w (fun x hx => digitsOK x (List.mem_cons_of_mem d hx))
    rw [len,mass] at raw
    have h := List.all_eq_true.mp (pass d (digitsOK d List.mem_cons_self)) w raw
    change (!(decide ((d::w).count 0 ≤ bound ∧ (d::w).count 3 ≤ 1)) ||
      (decide ((selectMove (d::w)).turn < k) && accept k ((selectMove (d::w)).word (d::w))))=true at h
    simpa only [decide_eq_true (And.intro zero triple),Bool.not_true,Bool.false_or,
      Bool.and_eq_true_iff,decide_eq_true_eq] using h

theorem route9 (w : List Nat) (len : w.length=9) (sum : w.sum=15)
    (digitsOK : ∀ d∈w,d∈digits) (zero : w.count 0≤0) (triple : w.count 3≤1) :
    (selectMove w).turn<9 ∧ appendDigits "nine_leaf_" ((selectMove w).word w) ∈ DiskCovering.N28.Lower.B15.AnnularFans.keyGroups.flatten := by
  have h := checked (by decide) len sum digitsOK zero triple all9
  exact ⟨h.1,present_mem id nineIndex h.2⟩

theorem route10 (w : List Nat) (len : w.length=10) (sum : w.sum=15)
    (digitsOK : ∀ d∈w,d∈digits) (zero : w.count 0≤2) (triple : w.count 3≤1) :
    (selectMove w).turn<10 ∧ (selectMove w).word w ∈ DiskCovering.N28.Lower.B15.LeafRings.keyGroups.flatten := by
  have h := checked (by decide) len sum digitsOK zero triple all10
  exact ⟨h.1,present_mem priceKey priceIndex h.2⟩

theorem route11 (w : List Nat) (len : w.length=11) (sum : w.sum=15)
    (digitsOK : ∀ d∈w,d∈digits) (zero : w.count 0≤5) (triple : w.count 3≤1) :
    (selectMove w).turn<11 ∧ (selectMove w).word w ∈ DiskCovering.N28.Lower.B15.LeafRings.keyGroups.flatten := by
  have h := checked (by decide) len sum digitsOK zero triple all11
  exact ⟨h.1,present_mem priceKey priceIndex h.2⟩

end DiskCovering.N28.Lower.B15.LeafDomain

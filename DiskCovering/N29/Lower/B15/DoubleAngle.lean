module

public import DiskCovering.N29.Lower.B15.Turns

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenTen
open K10.Classification.FifteenTen (count)
open DiskCovering.N29.Lower.Classification (positiveOwners)
open Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section

/-- The sum of the positive signed half-angles paid by each individual
physical supporter is bounded by its own cone, even when it supports two faces.
No order or geometric independence of the two supported edges is assumed. -/
theorem cone_payment {n k : ℕ} {d : Fin n→Point} {o : Fin k→Fin n} {a : Lifts k}
    (owns : ∀ i,o i∈positiveOwners d) (positive : ∀ i,0≤(a i).val)
    (turn : (∑ i,(a i).val)=2*Real.pi) (paid : Real.pi≤DiskCovering.N29.Lower.B15.Classification.FifteenTurns.credit (positiveOwners d) d o a) :
    ∀ y∈positiveOwners d,(∑ i∈Finset.univ.filter (fun i => o i=y),(a i).val/2)≤DiskCovering.N29.Lower.B15.Classification.FifteenTurns.cone d y := by
  let O := ↥(positiveOwners d)
  let key : Fin k→O := fun i => ⟨o i,owns i⟩
  let V : O→ℝ := fun y => ∑ i∈Finset.univ.filter (fun i => o i=y.val),(a i).val/2
  have sum : (∑ y,V y)=Real.pi := by
    have byside (i : Fin k) : (∑ y : O,if o i=y.val then (a i).val/2 else 0)=(a i).val/2 := by
      have eq (y : O) : o i=y.val ↔ key i=y :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      simp only [eq]
      rw [Finset.sum_eq_single_of_mem (key i) (Finset.mem_univ _)]
      · exact ite_eq_left rfl
      · intro y _ ne
        exact ite_eq_right ne.symm
    calc
      _ = ∑ y : O, ∑ i,if o i=y.val then (a i).val/2 else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        dsimp only [V]
        rw [Finset.sum_filter]
      _ = ∑ i,∑ y : O,if o i=y.val then (a i).val/2 else 0 := Finset.sum_comm
      _ = Real.pi := by simp_rw [byside];rw [←Finset.sum_div,turn];ring
  have capped : Real.pi≤∑ y : O,min (V y) (DiskCovering.N29.Lower.B15.Classification.FifteenTurns.cone d y.val) := by
    have same (i : Fin k) : max (a i).val 0=(a i).val := max_eq_left (positive i)
    simpa only [DiskCovering.N29.Lower.B15.Classification.FifteenTurns.credit,V,same] using paid
  intro y yo
  let t : O := ⟨y,yo⟩
  by_contra! bad
  have smaller : min (V t) (DiskCovering.N29.Lower.B15.Classification.FifteenTurns.cone d t.val)<V t := lt_of_le_of_lt (min_le_right _ _) bad
  have diff := Finset.sum_lt_sum (fun j (_ : j∈(Finset.univ:Finset O)) => min_le_left (V j) (DiskCovering.N29.Lower.B15.Classification.FifteenTurns.cone d j.val))
    ⟨t,Finset.mem_univ _,smaller⟩
  linarith only [sum,capped,diff]

/-- True forward lifts on every edge of the ten-shell B15 ring. -/
theorem positive {k : ℕ} {a : Lifts k} (ten : k=10) (forward : DiskCovering.N29.Lower.B15.Classification.FifteenTurns.Forward a) : ∀ i,0≤(a i).val := by
  obtain ⟨U,count,pos⟩ := forward
  have all : U=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [count,ten])
  exact fun i => pos i (by rw [all];exact Finset.mem_univ _)
end
end DiskCovering.N29.Lower.B15.Classification.FifteenTen

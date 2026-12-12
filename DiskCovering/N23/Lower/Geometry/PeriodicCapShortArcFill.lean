module

public import DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! A short oriented interval with both endpoints in one periodic
cap stays in that cap. Its length is compared with the cap's entire
complement, so the proof retains the original orientation and rules
out a change of integer lift. This says nothing about the full disk
footprint of an owner whose assigned interval is being filled.
-/
namespace DiskCovering.N23.Lower.Geometry.PeriodicCapShortArcFill

open DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps
noncomputable section

theorem add_int_iff (c w t : ℝ) (j : ℤ) :
    PeriodicCap c w (t+(j : ℝ)) ↔ PeriodicCap c w t := by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k-j,?_⟩
    have he : t-c-((k-j : ℤ) : ℝ)=t+(j : ℝ)-c-(k : ℝ) := by
      push_cast
      ring
    rwa [he]
  · rintro ⟨k,hk⟩
    refine ⟨k+j,?_⟩
    have he : t+(j : ℝ)-c-((k+j : ℤ) : ℝ)=t-c-(k : ℝ) := by
      push_cast
      ring
    rwa [he]

/-- Both endpoint representatives have the same integer lift.
The strict complement-length bound excludes the forward jump; the
original endpoint order excludes the backward jump.
-/
theorem common_lift {c w lo hi : ℝ}
    (hw : w<1) (horder : lo≤hi) (hshort : hi-lo<1-w)
    (hlo : PeriodicCap c w lo) (hhi : PeriodicCap c w hi) :
    ∃ k : ℤ,∀ t∈Set.Icc lo hi,|t-c-(k : ℝ)|≤w/2 := by
  obtain ⟨k,hk⟩ := hlo
  obtain ⟨l,hl⟩ := hhi
  have hk' := abs_le.mp hk
  have hl' := abs_le.mp hl
  have hdiffLow : (-1 : ℝ)<(l : ℝ)-(k : ℝ) := by
    linarith only [hk'.1,hl'.2,horder,hw]
  have hdiffHigh : (l : ℝ)-(k : ℝ)<1 := by
    linarith only [hk'.2,hl'.1,hshort]
  have hlowZ : (-1 : ℤ)<l-k := by exact_mod_cast hdiffLow
  have hhighZ : l-k<(1 : ℤ) := by exact_mod_cast hdiffHigh
  have he : l=k := by omega
  subst l
  refine ⟨k,?_⟩
  intro t ht
  apply abs_le.mpr
  constructor
  · linarith only [hk'.1,ht.1]
  · linarith only [hl'.2,ht.2]

theorem interval {c w lo hi : ℝ}
    (hw : w<1) (horder : lo≤hi) (hshort : hi-lo<1-w)
    (hlo : PeriodicCap c w lo) (hhi : PeriodicCap c w hi)
    {t : ℝ} (ht : t∈Set.Icc lo hi) : PeriodicCap c w t := by
  obtain ⟨k,hk⟩ := common_lift hw horder hshort hlo hhi
  exact ⟨k,hk t ht⟩

/-- An arbitrary real turn is moved by a known integer into a
specified one-turn period. The integer is retained for exact transport
of periodic-cap membership to the original turn.
-/
theorem shifted_into_period (a t : ℝ) :
    ∃ k : ℤ,a<t+(k : ℝ) ∧ t+(k : ℝ)≤a+1 := by
  let k : ℤ := Int.floor (a-t)+1
  have hlo := Int.floor_le (a-t)
  have hhi := Int.lt_floor_add_one (a-t)
  have hk : (k : ℝ)=(Int.floor (a-t) : ℝ)+1 := by simp only [k,Int.cast_add,Int.cast_one]
  refine ⟨k,?_,?_⟩ <;> rw [hk] <;> linarith only [hlo,hhi]

end
end DiskCovering.N23.Lower.Geometry.PeriodicCapShortArcFill

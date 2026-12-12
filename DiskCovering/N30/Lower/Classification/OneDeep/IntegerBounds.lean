module

public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.N30.Lower.Classification.OneDeep.Tree

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.IntegerBounds

open DiskCovering.N30.Lower.Classification.TenDisk

open DiskCovering.N30.Lower.NativeKernel.IntegerBounds

def bounded (x : Int) : Prop := -1000000 ≤ x ∧ x ≤ 1000000
instance (x : Int) : Decidable (bounded x) := inferInstanceAs (Decidable (_ ∧ _))

abbrev boundedSpan (s : Span) := bounded s.lo ∧ bounded s.hi
abbrev boundedBox (b : Box) := boundedSpan b.x ∧ boundedSpan b.y

private theorem toInt_cast {x : Int} (h : bounded x) : x.toInt64.toInt = x := by
  exact Int64.toInt_ofInt_of_le (by unfold bounded at h; omega) (by unfold bounded at h; omega)

private theorem noWrap {x : Int} (h : -8000000000000 ≤ x ∧ x ≤ 8000000000000) :
    x.bmod (2^64) = x := by
  apply Int.bmod_eq_of_le <;> omega

private theorem max64_toInt (a b : Int64) : (max64 a b).toInt = max a.toInt b.toInt := by
  unfold max64
  split
  · rename_i lt
    exact (max_eq_right (Int64.lt_iff_toInt_lt.mp lt).le).symm
  · rename_i ge
    exact (max_eq_left (le_of_not_gt (fun lt => ge (Int64.lt_iff_toInt_lt.mpr lt)))).symm

@[inline] def gap64 (a b : Span) : Int64 :=
  max64 0 (max64 (a.lo.toInt64 - b.hi.toInt64) (b.lo.toInt64 - a.hi.toInt64))

@[inline] def maxGap64 (a b : Span) : Int64 :=
  max64 (a.hi.toInt64 - b.lo.toInt64) (b.hi.toInt64 - a.lo.toInt64)

private theorem gap64_eq {a b : Span} (ha : boundedSpan a) (hb : boundedSpan b) :
    (gap64 a b).toInt = gap a b := by
  simp only [gap64, gap, max64_toInt, Int64.toInt_zero, Int64.toInt_sub,
    toInt_cast ha.1, toInt_cast ha.2, toInt_cast hb.1, toInt_cast hb.2]
  rw [noWrap, noWrap] <;>
    obtain ⟨⟨al,ah⟩,bl,bh⟩ := And.intro ha hb <;>
    unfold bounded at al ah bl bh <;> omega

private theorem maxGap64_eq {a b : Span} (ha : boundedSpan a) (hb : boundedSpan b) :
    (maxGap64 a b).toInt = max (a.hi-b.lo) (b.hi-a.lo) := by
  simp only [maxGap64, max64_toInt, Int64.toInt_sub, toInt_cast ha.1, toInt_cast ha.2,
    toInt_cast hb.1, toInt_cast hb.2]
  rw [noWrap, noWrap] <;>
    obtain ⟨⟨al,ah⟩,bl,bh⟩ := And.intro ha hb <;>
    unfold bounded at al ah bl bh <;> omega

private theorem squareBound {x : Int} (h : -2000000 ≤ x ∧ x ≤ 2000000) :
    0 ≤ x*x ∧ x*x ≤ 4000000000000 := by
  constructor
  · exact mul_self_nonneg _
  · have hx : |x| ≤ 2000000 := abs_le.mpr h
    calc
      x*x = |x| * |x| := by simpa only [pow_two] using (sq_abs x).symm
      _ ≤ 2000000 * 2000000 :=
        mul_le_mul hx hx (abs_nonneg _) (by decide)
      _ = _ := by decide

private theorem energy_toInt {x y : Int64}
    (hx : -2000000 ≤ x.toInt ∧ x.toInt ≤ 2000000)
    (hy : -2000000 ≤ y.toInt ∧ y.toInt ≤ 2000000) :
    (x*x+y*y).toInt = x.toInt^2 + y.toInt^2 := by
  have px := squareBound hx
  have py := squareBound hy
  simp only [Int64.toInt_add, Int64.toInt_mul, pow_two]
  rw [noWrap (x := x.toInt*x.toInt) (by omega),
    noWrap (x := y.toInt*y.toInt) (by omega), noWrap (by omega)]

private theorem gapBound {a b : Span} (ha : boundedSpan a) (hb : boundedSpan b) :
    -2000000 ≤ gap a b ∧ gap a b ≤ 2000000 := by
  rcases ha with ⟨al,ah⟩
  rcases hb with ⟨bl,bh⟩
  unfold bounded at *
  unfold gap
  omega

private theorem maxGapBound {a b : Span} (ha : boundedSpan a) (hb : boundedSpan b) :
    -2000000 ≤ max (a.hi-b.lo) (b.hi-a.lo) ∧ max (a.hi-b.lo) (b.hi-a.lo) ≤ 2000000 := by
  rcases ha with ⟨al,ah⟩
  rcases hb with ⟨bl,bh⟩
  unfold bounded at *
  omega

private theorem compare (x : Int64) : (decide (x ≤ 100000000)) = decide (x.toInt ≤ 100000000) := by
  have constant : (100000000 : Int64).toInt = 100000000 := by decide +kernel
  have comparison : x ≤ (100000000 : Int64) ↔ x.toInt ≤ 100000000 := by
    rw [Int64.le_iff_toInt_le, constant]
  by_cases h : x.toInt ≤ 100000000
  · simp [comparison.mpr h, h]
  · simp [mt comparison.mp h, h]

@[inline] def hits (a b : Box) : Bool :=
  let dx := gap64 a.x b.x
  let dy := gap64 a.y b.y
  decide (dx*dx + dy*dy ≤ 100000000)

@[inline] def contains (a b : Box) : Bool :=
  let dx := maxGap64 a.x b.x
  let dy := maxGap64 a.y b.y
  decide (dx*dx + dy*dy ≤ 100000000)

theorem hits_eq {a b : Box} (ha : boundedBox a) (hb : boundedBox b) :
    hits a b = decide (distanceFloor a b ≤ 10000^2) := by
  unfold hits distanceFloor
  rw [compare, energy_toInt, gap64_eq ha.1 hb.1, gap64_eq ha.2 hb.2]
  · rfl
  · rw [gap64_eq ha.1 hb.1]; exact gapBound ha.1 hb.1
  · rw [gap64_eq ha.2 hb.2]; exact gapBound ha.2 hb.2

theorem contains_eq {a b : Box} (ha : boundedBox a) (hb : boundedBox b) :
    contains a b = insideBudget a b := by
  unfold contains insideBudget maxSquareGap
  rw [compare, energy_toInt, maxGap64_eq ha.1 hb.1, maxGap64_eq ha.2 hb.2]
  · rfl
  · rw [maxGap64_eq ha.1 hb.1]; exact maxGapBound ha.1 hb.1
  · rw [maxGap64_eq ha.2 hb.2]; exact maxGapBound ha.2 hb.2

theorem packedHits_eq {a b : Box} (ha : boundedBox a) (hb : boundedBox b) :
    packedHits (pack a) (pack b) = decide (distanceFloor a b ≤ 10000^2) :=
  hits_eq ha hb

theorem packedContains_eq {a b : Box} (ha : boundedBox a) (hb : boundedBox b) :
    packedContains (pack a) (pack b) = insideBudget a b :=
  contains_eq ha hb

end DiskCovering.N30.Lower.Classification.OneDeep.IntegerBounds

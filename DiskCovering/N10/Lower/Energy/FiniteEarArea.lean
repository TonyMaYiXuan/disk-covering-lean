module

public import DiskCovering.N10.Lower.Geometry.EarAreaGeometry
public import DiskCovering.Geometry.Wheel.FiniteWheelArea

@[expose] public section

/-!
Finite, actual-point area reduction for a wheel with any number of boundary
ears. The ear labels form a finite set; adjacent ears are allowed. The local
signed chain identity telescopes to pi, and absolute triangle/polygon terms
dominate that signed expression. The upper bound uses the same actual points,
the rational pentagon certificate, and the concave real function G.

No simplicity, disjointness, measure decomposition, classification conclusion,
or area inequality is a field of `EarGeometry`. The separate actual-cover
extraction is implemented in N10/ActualEarGeometry and consumed by its lower
bound; this common module retains only the parameterized finite-area theorem.
-/

namespace DiskCovering.N10.Lower.Energy.FiniteEarArea
open DiskCovering.Geometry.Basic (cross dot length sqNorm vadd vsmul vsub)

open scoped BigOperators
open DiskCovering.Geometry.Wheel.WheelTriangleGeometry DiskCovering.N10.Lower.Geometry.EarAreaGeometry
open DiskCovering.Geometry.Wheel.FiniteWheelArea
noncomputable section

structure EarData (q : ℕ) where
  central : Point
  inner : Fin q → Point
  ring : Fin q → Point
  left : Fin q → Point
  right : Fin q → Point
  arcMid : Fin q → Point
  gapMid : Fin q → Point
  epsilon : Fin q → ℝ
  halfArc : Fin q → ℝ
  gapHalfArc : Fin q → ℝ
  ears : Finset (Fin q)

namespace EarData

def polygon {q : ℕ} (D : EarData q) (hq : 0 < q) (i : Fin q) : ℝ :=
  DiskCovering.Geometry.Basic.PentagonArea.signedArea (D.right i) (D.ring i) (D.inner i)
    (D.ring (nextIndex hq i)) (D.left (nextIndex hq i))

def innerArea {q : ℕ} (D : EarData q) (hq : 0 < q) : ℝ :=
  ∑ i, triangleArea D.central (D.inner i) (D.inner (nextIndex hq i))

def sharedArea {q : ℕ} (D : EarData q) (hq : 0 < q) : ℝ :=
  ∑ i, triangleArea (D.ring (nextIndex hq i)) (D.inner i) (D.inner (nextIndex hq i))

def polygonArea {q : ℕ} (D : EarData q) (hq : 0 < q) : ℝ := ∑ i, |D.polygon hq i|

def curvedArea {q : ℕ} (D : EarData q) : ℝ :=
  ∑ i, DiskCovering.Geometry.Wheel.WheelTriangleGeometry.arcContribution (D.arcMid i) (D.halfArc i) (D.ring i)

def gapArea {q : ℕ} (D : EarData q) : ℝ :=
  ∑ i, DiskCovering.Geometry.Wheel.WheelArcCalculus.segment (D.gapHalfArc i)

def totalArea {q : ℕ} (D : EarData q) (hq : 0 < q) : ℝ :=
  D.innerArea hq + D.sharedArea hq + D.polygonArea hq + D.gapArea + D.curvedArea

def signedTotalArea {q : ℕ} (D : EarData q) (hq : 0 < q) : ℝ :=
  ∑ i, (-signedTriangleArea D.central (D.inner i) (D.inner (nextIndex hq i)) +
    signedTriangleArea (D.ring (nextIndex hq i)) (D.inner i) (D.inner (nextIndex hq i)) +
    D.polygon hq i +
    DiskCovering.Geometry.Wheel.WheelTriangleGeometry.arcContribution (D.arcMid i) (D.halfArc i) (D.ring i) +
    DiskCovering.Geometry.Wheel.WheelArcCalculus.segment (D.gapHalfArc i))

def earIndicator {q : ℕ} (D : EarData q) (i : Fin q) : ℝ :=
  if i ∈ D.ears then 1 else 0

theorem sum_earIndicator {q : ℕ} (D : EarData q) :
    (∑ i, D.earIndicator i) = (D.ears.card : ℝ) := by
  classical
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => i ∈ D.ears), (1 : ℝ) := by
      rw [Finset.sum_filter]
      rfl
    _ = (D.ears.card : ℝ) := by simp

end EarData

/-- Local facts about actual center, inner-vertex and boundary-point data.
The gaps with no ear have zero angle. No restrictions on ear positions are
imposed, and all edge bounds are derived from the same points. -/
structure EarGeometry {q : ℕ} (D : EarData q) (hq : 0 < q) (r : ℝ) (e : ℕ) : Prop where
  ear_count : D.ears.card = e
  epsilon_mem : ∀ i, D.epsilon i ∈ Set.Icc (0 : ℝ) Real.pi
  epsilon_sum_le : (∑ i, D.epsilon i) ≤ 2 * Real.pi
  inner_gram : ∀ i,
    dot (vsub (D.inner i) D.central) (vsub (D.inner (nextIndex hq i)) D.central) =
      length (vsub (D.inner i) D.central) *
        length (vsub (D.inner (nextIndex hq i)) D.central) * Real.cos (D.epsilon i)
  inner_central : ∀ i, sqDist (D.inner i) D.central ≤ r ^ 2
  shared_left : ∀ i, sqDist (D.inner i) D.central = sqDist (D.inner i) (D.ring i)
  shared_next : ∀ i, sqDist (D.inner i) D.central =
    sqDist (D.inner i) (D.ring (nextIndex hq i))
  arcMid_unit : ∀ i, sqNorm (D.arcMid i) = 1
  gapMid_unit : ∀ i, sqNorm (D.gapMid i) = 1
  own_left : ∀ i, D.left i = arcPlus (D.arcMid i) (D.halfArc i)
  own_right : ∀ i, D.right i = arcMinus (D.arcMid i) (D.halfArc i)
  gap_left : ∀ i, D.right i = arcPlus (D.gapMid i) (D.gapHalfArc i)
  gap_right : ∀ i, D.left (nextIndex hq i) = arcMinus (D.gapMid i) (D.gapHalfArc i)
  halfArc_mem : ∀ i, D.halfArc i ∈ Set.Icc (0 : ℝ) (Real.arcsin r)
  gapHalfArc_mem : ∀ i, D.gapHalfArc i ∈ Set.Icc (0 : ℝ) (Real.arcsin r)
  gap_zero : ∀ i, i ∉ D.ears → D.gapHalfArc i = 0
  arc_sum : (∑ i, D.halfArc i) + (∑ i, D.gapHalfArc i) = Real.pi
  left_ring : ∀ i, sqDist (D.left i) (D.ring i) ≤ r ^ 2
  right_ring : ∀ i, sqDist (D.right i) (D.ring i) ≤ r ^ 2

theorem signedTotalArea_eq_pi {q e : ℕ} {D : EarData q} {hq : 0 < q} {r : ℝ}
    (G : EarGeometry D hq r e) : D.signedTotalArea hq = Real.pi := by
  have ho := sum_nextIndex hq (fun i => cross D.central (D.inner i))
  have hp := sum_nextIndex hq (fun i => cross (D.ring i) (D.inner i))
  have hL := sum_nextIndex hq (fun i => cross (D.ring i) (D.left i))
  calc
    _ = ∑ i, (D.halfArc i + D.gapHalfArc i +
        (cross D.central (D.inner (nextIndex hq i)) - cross D.central (D.inner i) +
          cross (D.ring i) (D.inner i) -
          cross (D.ring (nextIndex hq i)) (D.inner (nextIndex hq i)) +
          cross (D.ring (nextIndex hq i)) (D.left (nextIndex hq i)) -
          cross (D.ring i) (D.left i)) / 2) := by
      apply Finset.sum_congr rfl
      intro i _
      exact signed_chain_identity (G.own_left i) (G.own_right i)
        (G.gapMid_unit i) (G.gap_left i) (G.gap_right i)
    _ = (∑ i, D.halfArc i) + (∑ i, D.gapHalfArc i) +
        ((∑ i, cross D.central (D.inner (nextIndex hq i))) -
          (∑ i, cross D.central (D.inner i)) +
          (∑ i, cross (D.ring i) (D.inner i)) -
          (∑ i, cross (D.ring (nextIndex hq i)) (D.inner (nextIndex hq i))) +
          (∑ i, cross (D.ring (nextIndex hq i)) (D.left (nextIndex hq i))) -
          (∑ i, cross (D.ring i) (D.left i))) / 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]
    _ = Real.pi := by rw [ho, hp, hL, G.arc_sum]; ring

theorem signedTotalArea_le_totalArea {q : ℕ} (D : EarData q) (hq : 0 < q) :
    D.signedTotalArea hq ≤ D.totalArea hq := by
  calc
    _ ≤ ∑ i, (triangleArea D.central (D.inner i) (D.inner (nextIndex hq i)) +
        triangleArea (D.ring (nextIndex hq i)) (D.inner i) (D.inner (nextIndex hq i)) +
        |D.polygon hq i| +
        DiskCovering.Geometry.Wheel.WheelTriangleGeometry.arcContribution (D.arcMid i) (D.halfArc i) (D.ring i) +
        DiskCovering.Geometry.Wheel.WheelArcCalculus.segment (D.gapHalfArc i)) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := neg_signedTriangleArea_le D.central (D.inner i) (D.inner (nextIndex hq i))
      have hm := signedTriangleArea_le (D.ring (nextIndex hq i)) (D.inner i)
        (D.inner (nextIndex hq i))
      have hp := le_abs_self (D.polygon hq i)
      linarith
    _ = D.totalArea hq := by
      unfold EarData.totalArea EarData.innerArea EarData.sharedArea EarData.polygonArea
        EarData.curvedArea EarData.gapArea
      simp only [Finset.sum_add_distrib]
      ring

theorem pi_le_totalArea {q e : ℕ} {D : EarData q} {hq : 0 < q} {r : ℝ}
    (G : EarGeometry D hq r e) : Real.pi ≤ D.totalArea hq := by
  rw [← signedTotalArea_eq_pi G]
  exact signedTotalArea_le_totalArea D hq

theorem inner_pair_area_le {q e : ℕ} {D : EarData q} {hq : 0 < q} {r : ℝ}
    (hq2 : 4 ≤ q) (hr0 : 0 ≤ r) (G : EarGeometry D hq r e) :
    D.innerArea hq + D.sharedArea hq ≤
      (q : ℝ) * r ^ 2 * Real.sin (2 * Real.pi / (q : ℝ)) := by
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqreal : 4 ≤ (q : ℝ) := by exact_mod_cast hq2
  have hmeanMem : 2 * Real.pi / (q : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor
    · positivity
    · apply (div_le_iff₀ hqpos).2
      nlinarith [Real.pi_pos]
  have hmeanEq : (q : ℝ) * (2 * Real.pi / (q : ℝ)) = 2 * Real.pi := by
    field_simp [ne_of_gt hqpos]
  have hshared : D.sharedArea hq = D.innerArea hq := by
    apply Finset.sum_congr rfl
    intro i _
    exact (triangleArea_eq_of_shared_equidistance
      (G.shared_next i) (G.shared_left (nextIndex hq i))).symm
  have hinner : D.innerArea hq ≤ ∑ i, r ^ 2 * Real.sin (D.epsilon i) / 2 := by
    apply Finset.sum_le_sum
    intro i _
    exact triangleArea_le_of_radius hr0 (G.epsilon_mem i).1 (G.epsilon_mem i).2
      (G.inner_central i) (G.inner_central (nextIndex hq i)) (G.inner_gram i)
  have hsin : (∑ i, Real.sin (D.epsilon i)) ≤
      (q : ℝ) * Real.sin (2 * Real.pi / (q : ℝ)) := by
    have h := sum_sin_le_tangent D.epsilon hmeanMem G.epsilon_mem
    rw [hmeanEq] at h
    have hcos : 0 ≤ Real.cos (2 * Real.pi / (q : ℝ)) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · have hn : 0 ≤ 2 * Real.pi / (q : ℝ) := by positivity
        linarith [Real.pi_pos]
      · apply (div_le_iff₀ hqpos).2
        nlinarith [Real.pi_pos]
    have hcorrection := mul_nonpos_of_nonneg_of_nonpos hcos
      (sub_nonpos.mpr G.epsilon_sum_le)
    linarith
  have hweighted : (∑ i, r ^ 2 * Real.sin (D.epsilon i) / 2) ≤
      (q : ℝ) * r ^ 2 * Real.sin (2 * Real.pi / (q : ℝ)) / 2 := by
    calc
      _ = r ^ 2 / 2 * (∑ i, Real.sin (D.epsilon i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ r ^ 2 / 2 * ((q : ℝ) * Real.sin (2 * Real.pi / (q : ℝ))) :=
        mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = _ := by ring
  rw [hshared]
  linarith

theorem polygon_term_le {q e : ℕ} {D : EarData q} {hq : 0 < q} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (G : EarGeometry D hq r e) (i : Fin q) :
    |D.polygon hq i| ≤ r ^ 2 +
      (DiskCovering.Geometry.Basic.PentagonArea.areaBound - 1) * r ^ 2 * D.earIndicator i := by
  classical
  have hpc : sqDist (D.inner i) (D.ring i) ≤ r ^ 2 := by
    rw [← G.shared_left i]
    exact G.inner_central i
  have hpd : sqDist (D.inner i) (D.ring (nextIndex hq i)) ≤ r ^ 2 := by
    rw [← G.shared_next i]
    exact G.inner_central i
  by_cases hi : i ∈ D.ears
  · have hlong : sqDist (D.left (nextIndex hq i)) (D.right i) ≤ 4 * r ^ 2 := by
      rw [G.gap_right i, G.gap_left i]
      exact arc_chord_sq_le (G.gapMid_unit i) hr0 hr1 (G.gapHalfArc_mem i)
    have h := DiskCovering.Geometry.Basic.PentagonArea.absoluteArea_le_of_edge_bounds
      (D.right i) (D.ring i) (D.inner i) (D.ring (nextIndex hq i))
      (D.left (nextIndex hq i)) r (G.right_ring i)
      (by rw [sqDist_reverse]; exact hpc) hpd
      (by rw [sqDist_reverse]; exact G.left_ring (nextIndex hq i)) hlong
    change |D.polygon hq i| ≤ DiskCovering.Geometry.Basic.PentagonArea.areaBound * r ^ 2 at h
    simpa only [EarData.earIndicator, ite_eq_left hi] using
      h.trans_eq (by ring : DiskCovering.Geometry.Basic.PentagonArea.areaBound * r ^ 2 =
        r ^ 2 + (DiskCovering.Geometry.Basic.PentagonArea.areaBound - 1) * r ^ 2 * 1)
  · have hzero := G.gap_zero i hi
    have hsame : D.left (nextIndex hq i) = D.right i := by
      rw [G.gap_right i, G.gap_left i, hzero]
      simp [arcMinus, arcPlus, vsub, vadd, vsmul]
    have hRd : sqDist (D.right i) (D.ring (nextIndex hq i)) ≤ r ^ 2 := by
      rw [← hsame]
      exact G.left_ring (nextIndex hq i)
    have h := zero_gap_polygon_le hpc (G.right_ring i) hpd hRd
    change |DiskCovering.Geometry.Basic.PentagonArea.signedArea (D.right i) (D.ring i) (D.inner i)
      (D.ring (nextIndex hq i)) (D.right i)| ≤ r ^ 2 at h
    simpa only [EarData.polygon, hsame, EarData.earIndicator, ite_eq_right hi,
      mul_zero, add_zero] using h

theorem polygonArea_le {q e : ℕ} {D : EarData q} {hq : 0 < q} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (G : EarGeometry D hq r e) :
    D.polygonArea hq ≤ (e : ℝ) * DiskCovering.Geometry.Basic.PentagonArea.areaBound * r ^ 2 +
      ((q : ℝ) - (e : ℝ)) * r ^ 2 := by
  calc
    _ ≤ ∑ i, (r ^ 2 + (DiskCovering.Geometry.Basic.PentagonArea.areaBound - 1) * r ^ 2 * D.earIndicator i) :=
      Finset.sum_le_sum (fun i _ => polygon_term_le hr0 hr1 G i)
    _ = (q : ℝ) * r ^ 2 + (DiskCovering.Geometry.Basic.PentagonArea.areaBound - 1) * r ^ 2 * (e : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, EarData.sum_earIndicator, G.ear_count]
      simp
    _ = _ := by ring

theorem gap_angle_le {q e : ℕ} {D : EarData q} {hq : 0 < q} {r : ℝ}
    (G : EarGeometry D hq r e) :
    (∑ i, D.gapHalfArc i) ≤ (e : ℝ) * Real.arcsin r := by
  classical
  calc
    _ ≤ ∑ i, Real.arcsin r * D.earIndicator i := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ D.ears
      · simpa [EarData.earIndicator, hi] using (G.gapHalfArc_mem i).2
      · simp [EarData.earIndicator, hi, G.gap_zero i hi]
    _ = (e : ℝ) * Real.arcsin r := by
      rw [← Finset.mul_sum, EarData.sum_earIndicator, G.ear_count]
      ring

theorem own_arc_budget {q e : ℕ} {D : EarData q} {hq : 0 < q} {r : ℝ}
    (G : EarGeometry D hq r e) :
    Real.pi - (e : ℝ) * Real.arcsin r ≤ ∑ i, D.halfArc i := by
  linarith [gap_angle_le G, G.arc_sum]

theorem gapArea_le {q e : ℕ} {D : EarData q} {hq : 0 < q} {r : ℝ}
    (G : EarGeometry D hq r e) :
    D.gapArea ≤ (e : ℝ) * DiskCovering.Geometry.Wheel.WheelArcCalculus.segment (Real.arcsin r) := by
  classical
  have hmono : Monotone DiskCovering.Geometry.Wheel.WheelArcCalculus.segment := by
    simpa only [zero_mul, sub_zero] using
      DiskCovering.Geometry.Wheel.WheelArcCalculus.pricedSegment_monotone (mu := 0) (by norm_num)
  calc
    _ ≤ ∑ i, DiskCovering.Geometry.Wheel.WheelArcCalculus.segment (Real.arcsin r) * D.earIndicator i := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ D.ears
      · simpa [EarData.earIndicator, hi] using hmono (G.gapHalfArc_mem i).2
      · simp [EarData.earIndicator, hi, G.gap_zero i hi, DiskCovering.Geometry.Wheel.WheelArcCalculus.segment]
    _ = (e : ℝ) * DiskCovering.Geometry.Wheel.WheelArcCalculus.segment (Real.arcsin r) := by
      rw [← Finset.mul_sum, EarData.sum_earIndicator, G.ear_count]
      ring

theorem curvedArea_le_sum {q e : ℕ} {D : EarData q} {hq : 0 < q} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (G : EarGeometry D hq r e) :
    D.curvedArea ≤ ∑ i, DiskCovering.Geometry.Wheel.DirectArcArea.arcArea r (D.halfArc i) := by
  apply Finset.sum_le_sum
  intro i _
  exact arcContribution_le_arcArea (G.arcMid_unit i)
    (sine_le_radius hr0 hr1 (G.halfArc_mem i)).1
    (G.own_left i) (G.own_right i) (G.left_ring i) (G.right_ring i)

/-- The shared finite geometric estimate. Both final consumers below derive
their own arc bound from the proved concave function, rather than record it
as part of the geometric data. -/
theorem totalArea_le_with_arc_bound {q e : ℕ} {D : EarData q} {hq : 0 < q} {r B : ℝ}
    (hq2 : 4 ≤ q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (G : EarGeometry D hq r e)
    (hcurve : D.curvedArea ≤ B) :
    D.totalArea hq ≤ (q : ℝ) * r ^ 2 * Real.sin (2 * Real.pi / (q : ℝ)) +
      (e : ℝ) * DiskCovering.Geometry.Basic.PentagonArea.areaBound * r ^ 2 + ((q : ℝ) - (e : ℝ)) * r ^ 2 +
      (e : ℝ) * DiskCovering.Geometry.Wheel.WheelArcCalculus.segment (Real.arcsin r) + B := by
  have hi := inner_pair_area_le hq2 hr0 G
  have hp := polygonArea_le hr0 hr1 G
  have hg := gapArea_le G
  unfold EarData.totalArea
  linarith

/-- The sharp one-ear route: a negative-slope tangent and the remaining
boundary-angle budget produce q*G(a), with no mean-angle upper assumption. -/
theorem totalArea_le_tangent {q e : ℕ} {D : EarData q} {hq : 0 < q} {r a : ℝ}
    (hq2 : 4 ≤ q) (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (G : EarGeometry D hq r e)
    (ha : a ∈ Set.Ioo (0 : ℝ) (Real.arcsin r))
    (hslope : DiskCovering.Geometry.Wheel.DirectArcArea.arcAreaFirst r a ≤ 0)
    (hbase : (q : ℝ) * a ≤ Real.pi - (e : ℝ) * Real.arcsin r) :
    D.totalArea hq ≤ (q : ℝ) * r ^ 2 * Real.sin (2 * Real.pi / (q : ℝ)) +
      (e : ℝ) * DiskCovering.Geometry.Basic.PentagonArea.areaBound * r ^ 2 + ((q : ℝ) - (e : ℝ)) * r ^ 2 +
      (e : ℝ) * DiskCovering.Geometry.Wheel.WheelArcCalculus.segment (Real.arcsin r) +
      (q : ℝ) * DiskCovering.Geometry.Wheel.DirectArcArea.arcArea r a := by
  have hbudget : (q : ℝ) * a ≤ ∑ i, D.halfArc i := hbase.trans (own_arc_budget G)
  have hsum := DiskCovering.Geometry.Wheel.DirectArcArea.sum_arcArea_le_of_budget D.halfArc hr0 hrhalf
    ha hslope G.halfArc_mem hbudget
  exact totalArea_le_with_arc_bound hq2 hr0 (by linarith) G
    ((curvedArea_le_sum hr0 (by linarith) G).trans hsum)

/-- A global envelope bound handles any number or arrangement of ears.
Its scalar premise is proved from an actual tangent certificate in N10. -/
theorem totalArea_le_uniform {q e : ℕ} {D : EarData q} {hq : 0 < q} {r B : ℝ}
    (hq2 : 4 ≤ q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (G : EarGeometry D hq r e)
    (hglobal : ∀ u ∈ Set.Icc (0 : ℝ) (Real.arcsin r), DiskCovering.Geometry.Wheel.DirectArcArea.arcArea r u ≤ B) :
    D.totalArea hq ≤ (q : ℝ) * r ^ 2 * Real.sin (2 * Real.pi / (q : ℝ)) +
      (e : ℝ) * DiskCovering.Geometry.Basic.PentagonArea.areaBound * r ^ 2 + ((q : ℝ) - (e : ℝ)) * r ^ 2 +
      (e : ℝ) * DiskCovering.Geometry.Wheel.WheelArcCalculus.segment (Real.arcsin r) + (q : ℝ) * B := by
  have hsum : (∑ i, DiskCovering.Geometry.Wheel.DirectArcArea.arcArea r (D.halfArc i)) ≤ (q : ℝ) * B := by
    calc
      _ ≤ ∑ _i : Fin q, B := Finset.sum_le_sum (fun i _ => hglobal _ (G.halfArc_mem i))
      _ = _ := by simp
  exact totalArea_le_with_arc_bound hq2 hr0 hr1 G ((curvedArea_le_sum hr0 hr1 G).trans hsum)

end
end DiskCovering.N10.Lower.Energy.FiniteEarArea

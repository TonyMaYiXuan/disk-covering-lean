module

public import DiskCovering.Geometry.Basic.VectorAngle
public import DiskCovering.Geometry.Wheel.PolarChordDistance
public import DiskCovering.Geometry.UnitDiskVoronoi.Boundary
public import DiskCovering.Geometry.FiniteComplex.FiniteIntervalPacking

@[expose] public section

/-!
Angular packing of actual planar positive cones.

Each unoriented angle is the arccos angle of the actual endpoint vectors.
The proof constructs polar lifts, proves that the intervening unit-circle
points are positive linear combinations of the endpoints, cuts the circle
at one actual cone endpoint, and applies finite real-interval packing.
No ordering, full winding, angle-sum input, or two-dimensional measure is
required. The only separation input is actual disjointness of positive cones.
-/

namespace DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking
open DiskCovering.Geometry.Basic (cross dot length length_sq sqNorm vadd vsmul)

open Basic.VectorAngle Wheel.PolarChordDistance
open scoped BigOperators
noncomputable section

def unit (a : ℝ) : Point := polarPoint 1 a

def PositiveCone (u v w : Point) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ w = vadd (vsmul a u) (vsmul b v)

theorem positiveCone_symm {u v w : Point} : PositiveCone u v w ↔ PositiveCone v u w := by
  constructor <;> rintro ⟨a, b, ha, hb, hw⟩
  · refine ⟨b, a, hb, ha, ?_⟩
    rw [hw]
    unfold vadd vsmul
    ext <;> ring
  · refine ⟨b, a, hb, ha, ?_⟩
    rw [hw]
    unfold vadd vsmul
    ext <;> ring

theorem unit_add_two_pi (a : ℝ) : unit (a + 2 * Real.pi) = unit a := by
  simp [unit, polarPoint, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem polar_add_two_pi (R a : ℝ) :
    polarPoint R (a + 2 * Real.pi) = polarPoint R a := by
  simp [polarPoint, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem cross_polar (R S a b : ℝ) :
    cross (polarPoint R a) (polarPoint S b) = R * S * Real.sin (b - a) := by
  unfold cross polarPoint
  rw [Real.sin_sub]
  ring

/-- A genuine nonzero vector has a polar lift in the half-open full turn. -/
theorem exists_phase {u : Point} (hu : 0 < length u) :
    ∃ a, a ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ u = polarPoint (length u) a := by
  have hune : length u ≠ 0 := ne_of_gt hu
  let e := vsmul (1 / length u) u
  have he : sqNorm e = 1 := by
    dsimp [e, sqNorm, vsmul]
    have hsq := length_sq u
    unfold sqNorm at hsq
    field_simp [hune]
    nlinarith [hsq]
  obtain ⟨t, ht, hp⟩ := DiskCovering.Geometry.UnitDiskVoronoi.exists_boundary_turn_param he
  let a := 2 * Real.pi * t
  have ha0 : 0 ≤ a := mul_nonneg (by positivity) ht.1
  have ha2 : a ≤ 2 * Real.pi := by dsimp [a]; nlinarith [ht.2, Real.pi_pos]
  have hx : Real.cos a = u.1 / length u := by
    simpa [a, e, DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint, vsmul, div_eq_mul_inv, mul_comm] using
      congrArg Prod.fst hp
  have hy : Real.sin a = u.2 / length u := by
    simpa [a, e, DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint, vsmul, div_eq_mul_inv, mul_comm] using
      congrArg Prod.snd hp
  have hrep : u = polarPoint (length u) a := by
    apply Prod.ext <;> simp only [polarPoint, hx, hy] <;> field_simp [hune]
  by_cases ha : a = 2 * Real.pi
  · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    simpa [ha, polarPoint] using hrep
  · exact ⟨a, ⟨ha0, lt_of_le_of_ne ha2 ha⟩, hrep⟩

/-- The signed cross product selects the positive angle branch at the
actual second endpoint. -/
theorem second_endpoint_phase {u v : Point} {a : ℝ}
    (hcross : 0 < cross u v) (hu : u = polarPoint (length u) a) :
    v = polarPoint (length v) (a + angle u v) := by
  have hR : length u ≠ 0 := ne_of_gt (lengths_pos_of_cross_pos hcross).1
  have hx : sqNorm u * v.1 = dot u v * u.1 - cross u v * u.2 := by
    unfold sqNorm dot cross
    ring
  have hy : sqNorm u * v.2 = dot u v * u.2 + cross u v * u.1 := by
    unfold sqNorm dot cross
    ring
  have hd := gram u v
  have hc := cross_eq_of_nonneg hcross.le
  have hux : u.1 = length u * Real.cos a := congrArg Prod.fst hu
  have huy : u.2 = length u * Real.sin a := congrArg Prod.snd hu
  apply Prod.ext
  · apply mul_left_cancel₀ (pow_ne_zero 2 hR)
    calc
      _ = dot u v * u.1 - cross u v * u.2 := by simpa only [length_sq] using hx
      _ = _ := by
        rw [hd, hc, hux, huy]
        simp only [polarPoint, Real.cos_add]
        ring
  · apply mul_left_cancel₀ (pow_ne_zero 2 hR)
    calc
      _ = dot u v * u.2 + cross u v * u.1 := by simpa only [length_sq] using hy
      _ = _ := by
        rw [hd, hc, hux, huy]
        simp only [polarPoint, Real.sin_add]
        ring

/-- Cramer's rule with strictly positive actual determinants. -/
theorem positiveCone_of_cross {u v w : Point}
    (huv : 0 < cross u v) (huw : 0 < cross u w) (hwv : 0 < cross w v) :
    PositiveCone u v w := by
  refine ⟨cross w v / cross u v, cross u w / cross u v,
    div_pos hwv huv, div_pos huw huv, ?_⟩
  have hne : cross u v ≠ 0 := ne_of_gt huv
  apply Prod.ext <;> unfold vadd vsmul <;>
    field_simp [hne] <;> unfold cross <;> ring

theorem unit_mem_positiveCone {u v : Point} {a x : ℝ}
    (huv : 0 < cross u v) (hu : u = polarPoint (length u) a)
    (hx : x ∈ Set.Ioo a (a + angle u v)) : PositiveCone u v (unit x) := by
  have hv := second_endpoint_phase huv hu
  have hang := angle_pos_lt_pi_of_cross_pos huv
  have hlen := lengths_pos_of_cross_pos huv
  apply positiveCone_of_cross huv
  · rw [hu]
    unfold unit
    rw [cross_polar, mul_one]
    apply mul_pos hlen.1
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, hang.2])
  · rw [hv]
    unfold unit
    rw [cross_polar, one_mul]
    apply mul_pos hlen.2
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1, hang.2])

/-- Positive cone coordinates are exactly a positive scaling of an open
point on the endpoint segment. This is the interface to actual support edges. -/
theorem positiveCone_as_open_segment {u v w : Point} (hw : PositiveCone u v w) :
    ∃ t s : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < s ∧
      w = vsmul s (vadd (vsmul t u) (vsmul (1 - t) v)) := by
  obtain ⟨a, b, ha, hb, hw⟩ := hw
  have hab : 0 < a + b := add_pos ha hb
  refine ⟨a / (a + b), a + b, ⟨div_pos ha hab, ?_⟩, hab, ?_⟩
  · exact (div_lt_one hab).2 (by linarith)
  · rw [hw]
    apply Prod.ext <;> unfold vadd vsmul <;> field_simp [ne_of_gt hab] <;> ring

/-- Cut at the start of one positive arc. Any other arc crossing the cut
would meet that selected arc after one full-turn translation. -/
theorem circle_intervals_fit {k : ℕ} (_hk : 0 < k) (lo width : Fin k → ℝ)
    (j : Fin k) (hwidth : ∀ i, 0 < width i ∧ width i < Real.pi)
    (hlo : ∀ i, lo j ≤ lo i ∧ lo i < lo j + 2 * Real.pi)
    (hdisjoint : ∀ i i', i ≠ i' → ∀ x, x ∈ Set.Ioo (lo i) (lo i + width i) →
      ∀ y, y ∈ Set.Ioo (lo i') (lo i' + width i') → unit x ≠ unit y) :
    ∀ i, lo i + width i ≤ lo j + 2 * Real.pi := by
  intro i
  by_cases hij : i = j
  · subst i
    linarith [(hwidth j).2, Real.pi_pos]
  · by_contra! hbad
    let x := lo j + min (lo i + width i - (lo j + 2 * Real.pi)) (width j) / 2
    have hmin : 0 < min (lo i + width i - (lo j + 2 * Real.pi)) (width j) :=
      lt_min (by linarith) (hwidth j).1
    have hbound0 := min_le_left (lo i + width i - (lo j + 2 * Real.pi)) (width j)
    have hbound1 := min_le_right (lo i + width i - (lo j + 2 * Real.pi)) (width j)
    have hxj : x ∈ Set.Ioo (lo j) (lo j + width j) := by
      dsimp [x]
      constructor <;> linarith
    have hxi : x + 2 * Real.pi ∈ Set.Ioo (lo i) (lo i + width i) := by
      have hstart := (hlo i).2
      dsimp [x]
      constructor <;> linarith
    exact hdisjoint i j hij (x + 2 * Real.pi) hxi x hxj (unit_add_two_pi x)

/-- The total angle of finitely many actually disjoint positive cones is
at most one full turn. No once-around assumption is used. -/
theorem angle_sum_le_two_pi_of_cross_pos {k : ℕ} (hk : 0 < k)
    (u v : Fin k → Point)
    (hcross : ∀ i, 0 < cross (u i) (v i))
    (hcones : ∀ i j, i ≠ j → ∀ w,
      PositiveCone (u i) (v i) w → PositiveCone (u j) (v j) w → False) :
    (∑ i, angle (u i) (v i)) ≤ 2 * Real.pi := by
  classical
  choose phase hphase hrep using
    (fun i => exists_phase (lengths_pos_of_cross_pos (hcross i)).1)
  let j : Fin k := ⟨0, hk⟩
  let lo : Fin k → ℝ := fun i => if phase i < phase j then phase i + 2 * Real.pi else phase i
  have hlo_j : lo j = phase j := by simp [lo]
  have hlo (i : Fin k) : lo j ≤ lo i ∧ lo i < lo j + 2 * Real.pi := by
    rw [hlo_j]
    dsimp [lo]
    split_ifs with hi
    · constructor <;> linarith [(hphase i).1, (hphase i).2, (hphase j).1, (hphase j).2]
    · constructor <;> linarith [(hphase i).2, (hphase j).1]
  have hrep_lo (i : Fin k) : u i = polarPoint (length (u i)) (lo i) := by
    dsimp [lo]
    split_ifs
    · rw [polar_add_two_pi]
      exact hrep i
    · exact hrep i
  have hwidth (i : Fin k) := angle_pos_lt_pi_of_cross_pos (hcross i)
  have hdisjoint : ∀ i i', i ≠ i' → ∀ x,
      x ∈ Set.Ioo (lo i) (lo i + angle (u i) (v i)) → ∀ y,
      y ∈ Set.Ioo (lo i') (lo i' + angle (u i') (v i')) → unit x ≠ unit y := by
    intro i i' hii' x hx y hy heq
    have hfirst := unit_mem_positiveCone (hcross i) (hrep_lo i) hx
    have hsecond := unit_mem_positiveCone (hcross i') (hrep_lo i') hy
    rw [← heq] at hsecond
    exact hcones i i' hii' (unit x) hfirst hsecond
  have hfit := circle_intervals_fit hk lo (fun i => angle (u i) (v i)) j
    hwidth hlo hdisjoint
  have hpack := DiskCovering.Geometry.FiniteComplex.FiniteIntervalPacking.sum_lengths_le Finset.univ lo
    (fun i => lo i + angle (u i) (v i))
    (L := lo j) (H := lo j + 2 * Real.pi)
    (by linarith [Real.pi_pos])
    (fun i _ => ⟨(hlo i).1, by linarith [(hwidth i).1], hfit i⟩)
    (by
      intro i hi i' hi' hii' x hx hx'
      exact hdisjoint i i' hii' x hx x hx' rfl)
  simpa only [add_sub_cancel_left, add_sub_cancel_right] using hpack

/-- Endpoint orientation is irrelevant. The actual nonzero determinant
chooses the positive orientation for each separate cone. -/
theorem angle_sum_le_two_pi {k : ℕ} (hk : 0 < k) (u v : Fin k → Point)
    (hcross : ∀ i, cross (u i) (v i) ≠ 0)
    (hcones : ∀ i j, i ≠ j → ∀ w,
      PositiveCone (u i) (v i) w → PositiveCone (u j) (v j) w → False) :
    (∑ i, angle (u i) (v i)) ≤ 2 * Real.pi := by
  classical
  let u' := fun i => if 0 < cross (u i) (v i) then u i else v i
  let v' := fun i => if 0 < cross (u i) (v i) then v i else u i
  have hswap (i) : cross (v i) (u i) = -cross (u i) (v i) := by unfold cross; ring
  have hpos (i) : 0 < cross (u' i) (v' i) := by
    dsimp [u', v']
    split_ifs with hi
    · exact hi
    · rw [hswap]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hi) (hcross i))
  have hcone (i w) : PositiveCone (u' i) (v' i) w ↔ PositiveCone (u i) (v i) w := by
    dsimp [u', v']
    split_ifs
    · rfl
    · exact positiveCone_symm
  have hangle (i) : angle (u' i) (v' i) = angle (u i) (v i) := by
    dsimp [u', v']
    split_ifs
    · rfl
    · exact angle_symm _ _
  have h := angle_sum_le_two_pi_of_cross_pos hk u' v' hpos
    (fun i j hij w hi hj => hcones i j hij w ((hcone i w).mp hi) ((hcone j w).mp hj))
  simpa only [hangle] using h

end
end DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking

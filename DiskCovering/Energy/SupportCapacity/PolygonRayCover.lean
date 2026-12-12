module

public import DiskCovering.Energy.SupportCapacity.ComplexVectorAngle
public import DiskCovering.Geometry.CentralPatch.DiskRayCone

@[expose] public section

/-!
A positive winding supplies actual ray intersections with polygon edges.
The proof uses finite real lifts and a discrete intermediate-value argument.
It does not require convexity, star-shapedness, or a supplied ray-cover axiom.
Consequently repeated edge owners may be grouped in one physical disk before
applying the finite circular-cap measure inequality.
-/

namespace DiskCovering.Energy.SupportCapacity.PolygonRayCover
open Geometry.Basic (Rotation blend cross length sqNorm vsmul)

open DiskCovering.Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement Geometry.Wheel.PolarChordDistance Geometry.FiniteComplex.FiniteSectorPacking Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

def lift (p : ℕ → Point) (a : ℝ) (n : ℕ) : ℝ :=
  a + ∑ i ∈ Finset.range n, signedIncrement (p i) (p (i + 1))

theorem lift_zero (p : ℕ → Point) (a : ℝ) : lift p a 0 = a := by
  simp [lift]

theorem lift_succ (p : ℕ → Point) (a : ℝ) (i : ℕ) :
    lift p a (i + 1) = lift p a i + signedIncrement (p i) (p (i + 1)) := by
  simp only [lift, Finset.sum_range_succ]
  ring

theorem lift_rep (p : ℕ → Point) (a : ℝ) (n : ℕ)
    (hp : ∀ i ≤ n, 0 < length (p i))
    (hstart : p 0 = polarPoint (length (p 0)) a) :
    ∀ i ≤ n, p i = polarPoint (length (p i)) (lift p a i) := by
  intro i
  induction i with
  | zero => intro _; simpa only [lift_zero] using hstart
  | succ i ih =>
      intro hi
      rw [lift_succ]
      exact DiskCovering.Energy.SupportCapacity.AngleIncrement.second_endpoint_phase (hp i (by omega))
        (hp (i + 1) hi) (ih (by omega))

theorem upcross (v : ℕ → ℝ) (x : ℝ) (n : ℕ)
    (hstart : v 0 < x) (hend : x ≤ v n) :
    ∃ i < n, v i < x ∧ x ≤ v (i + 1) := by
  induction n with
  | zero => exact (not_lt_of_ge hend hstart).elim
  | succ n ih =>
      by_cases h : x ≤ v n
      · obtain ⟨i, hi, hix⟩ := ih h
        exact ⟨i, by omega, hix⟩
      · exact ⟨n, by omega, lt_of_not_ge h, hend⟩

theorem positive_cross_of_increment {p q : Point}
    (hp : 0 < length p) (hq : 0 < length q)
    (hδ : 0 < signedIncrement p q) (hπ : signedIncrement p q < Real.pi) :
    0 < cross p q := by
  have h := Geometry.Basic.SignedAngle.cross_value p q
  rw [signed_value_eq_increment hp hq] at h
  rw [h]
  exact mul_pos (mul_pos hp hq) (Real.sin_pos_of_pos_of_lt_pi hδ hπ)

/-- The initial point is on the positive x axis.  Every target direction
is reached by an actual segment in the finite walk. -/
theorem axis_ray_cover (p c : ℕ → Point) (R : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (hp : ∀ i ≤ n, 0 < length (p i))
    (hstart : p 0 = polarPoint (length (p 0)) 0)
    (hturn : 2 * Real.pi ≤ ∑ i ∈ Finset.range n,
      signedIncrement (p i) (p (i + 1)))
    (hshort : ∀ i < n, signedIncrement (p i) (p (i + 1)) < Real.pi)
    (hleft : ∀ i < n, sqDist (p i) (c i) ≤ (R i) ^ 2)
    (hright : ∀ i < n, sqDist (p (i + 1)) (c i) ≤ (R i) ^ 2) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ i < n, ∃ scale : ℝ, 0 < scale ∧
      sqDist (vsmul scale (boundaryPoint t)) (c i) ≤ (R i) ^ 2 := by
  intro t ht
  have hrep := lift_rep p 0 n hp hstart
  by_cases ht0 : t = 0
  · refine ⟨0, hn, length (p 0), hp 0 (by omega), ?_⟩
    have he : p 0 = vsmul (length (p 0)) (boundaryPoint t) := by
      calc
        p 0 = polarPoint (length (p 0)) 0 := hstart
        _ = _ := by rw [ht0]; simp [polarPoint, boundaryPoint, vsmul]
    rw [← he]
    exact hleft 0 hn
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hzero : lift p 0 0 < 2 * Real.pi * t := by
      rw [lift_zero]
      positivity
    have hend : 2 * Real.pi * t ≤ lift p 0 n := by
      have htone := mul_le_mul_of_nonneg_left ht.2
        (show 0 ≤ 2 * Real.pi by positivity)
      simp only [lift, zero_add]
      linarith
    obtain ⟨i, hi, hxlo, hxhi⟩ := upcross (lift p 0) (2 * Real.pi * t) n hzero hend
    by_cases heq : 2 * Real.pi * t = lift p 0 (i + 1)
    · refine ⟨i, hi, length (p (i + 1)), hp _ (by omega), ?_⟩
      have he : p (i + 1) = vsmul (length (p (i + 1))) (boundaryPoint t) := by
        calc
          p (i + 1) = polarPoint (length (p (i + 1))) (lift p 0 (i + 1)) :=
            hrep (i + 1) (by omega)
          _ = _ := by rw [← heq]; rfl
      rw [← he]
      exact hright i hi
    · have hxhi' : 2 * Real.pi * t < lift p 0 (i + 1) := lt_of_le_of_ne hxhi heq
      have hstep := lift_succ p 0 i
      have hδ : 0 < signedIncrement (p i) (p (i + 1)) := by linarith
      have hangle : Geometry.Basic.VectorAngle.angle (p i) (p (i + 1)) =
          signedIncrement (p i) (p (i + 1)) := by
        rw [← abs_signedIncrement (hp i (by omega)) (hp (i + 1) (by omega)),
          abs_of_pos hδ]
      have hcross := positive_cross_of_increment (hp i (by omega))
        (hp (i + 1) (by omega)) hδ (hshort i hi)
      have hcone := unit_mem_positiveCone hcross (hrep i (by omega))
        (show 2 * Real.pi * t ∈ Set.Ioo (lift p 0 i)
          (lift p 0 i + Geometry.Basic.VectorAngle.angle (p i) (p (i + 1))) from
          ⟨hxlo, by rw [hangle, ← hstep]; exact hxhi'⟩)
      obtain ⟨b, s, hb, hs, he⟩ := positiveCone_as_open_segment hcone
      have hblend : blend b (p i) (p (i + 1)) =
          vsmul (1 / s) (boundaryPoint t) := by
        have hu : unit (2 * Real.pi * t) = boundaryPoint t := by
          simp [unit, polarPoint, boundaryPoint]
        rw [hu] at he
        change boundaryPoint t = vsmul s (blend b (p i) (p (i + 1))) at he
        rw [he]
        apply Prod.ext <;> simp only [vsmul] <;> field_simp [hs.ne']
      refine ⟨i, hi, 1 / s, by positivity, ?_⟩
      rw [← hblend]
      exact Geometry.CentralPatch.DiskRayCone.blend_in_disk hb.1.le hb.2.le (hleft i hi) (hright i hi)

theorem increment_rotation (rot : Rotation) {p q : Point}
    (hp : 0 < length p) (hq : 0 < length q) :
    signedIncrement (rot.apply p) (rot.apply q) = signedIncrement p q := by
  have hp' : 0 < length (rot.apply p) := by
    simpa only [length, rot.sqNorm_apply] using hp
  have hq' : 0 < length (rot.apply q) := by
    simpa only [length, rot.sqNorm_apply] using hq
  rw [← signed_value_eq_increment hp' hq', Geometry.Basic.SignedAngle.rotation_value,
    signed_value_eq_increment hp hq]

/-- Shared disk-cap estimate for any positive-winding finite polygon.
Multiple edges with the same owner are charged exactly once. -/
theorem one_le_sum_widths {ι : Type*} [Fintype ι]
    (p : ℕ → Point) (owner : ℕ → ι) (c : ι → Point) (R : ι → ℝ)
    (n : ℕ) (hn : 0 < n)
    (hp : ∀ i ≤ n, 0 < length (p i))
    (hturn : 2 * Real.pi ≤ ∑ i ∈ Finset.range n,
      signedIncrement (p i) (p (i + 1)))
    (hshort : ∀ i < n, signedIncrement (p i) (p (i + 1)) < Real.pi)
    (hR : ∀ o, 0 ≤ R o) (hc : ∀ o, R o < length (c o))
    (hleft : ∀ i < n, sqDist (p i) (c (owner i)) ≤ (R (owner i)) ^ 2)
    (hright : ∀ i < n, sqDist (p (i + 1)) (c (owner i)) ≤ (R (owner i)) ^ 2) :
    1 ≤ ∑ o, Geometry.CentralPatch.DiskRayCone.width (c o) (R o) := by
  have hp0 : 0 < sqNorm (p 0) := by
    have h := hp 0 (by omega)
    exact Real.sqrt_pos.mp h
  let rot := Geometry.Basic.Rotation.align (p 0) hp0
  let q : ℕ → Point := fun i => rot.apply (p i)
  have hlen (x : Point) : length (rot.apply x) = length x := by
    simp only [length, rot.sqNorm_apply]
  have hq : ∀ i ≤ n, 0 < length (q i) := by
    intro i hi
    simpa only [q, hlen] using hp i hi
  have hstart : q 0 = polarPoint (length (q 0)) 0 := by
    have hq0 : q 0 = (length (p 0), 0) := by
      simpa only [q, rot, length] using Geometry.Basic.Rotation.align_axis (p 0) hp0
    rw [show length (q 0) = length (p 0) from hlen (p 0), hq0]
    simp only [polarPoint, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  have hincrement (i : ℕ) (hi : i < n) :
      signedIncrement (q i) (q (i + 1)) = signedIncrement (p i) (p (i + 1)) :=
    increment_rotation rot (hp i (by omega)) (hp (i + 1) (by omega))
  have hqturn : 2 * Real.pi ≤ ∑ i ∈ Finset.range n,
      signedIncrement (q i) (q (i + 1)) := by
    convert hturn using 1
    apply Finset.sum_congr rfl
    intro i hi
    exact hincrement i (Finset.mem_range.mp hi)
  have hqshort : ∀ i < n, signedIncrement (q i) (q (i + 1)) < Real.pi := by
    intro i hi
    rw [hincrement i hi]
    exact hshort i hi
  have hcover := axis_ray_cover q (fun i => rot.apply (c (owner i)))
    (fun i => R (owner i)) n hn hq hstart hqturn hqshort
    (fun i hi => by simpa only [q, rot.sqDist_apply] using hleft i hi)
    (fun i hi => by simpa only [q, rot.sqDist_apply] using hright i hi)
  have h := Geometry.CentralPatch.DiskRayCone.one_le_sum_widths (fun o => rot.apply (c o)) R hR
    (fun o => by simpa only [hlen] using hc o) (by
      intro t ht
      obtain ⟨i, _hi, s, hs, hd⟩ := hcover t ht
      exact ⟨owner i, s, hs, hd⟩)
  simpa only [Geometry.CentralPatch.DiskRayCone.width, hlen] using h


end
end DiskCovering.Energy.SupportCapacity.PolygonRayCover

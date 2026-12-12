module

public import DiskCovering.Geometry.Circle.CircleDiskCapacity
public import DiskCovering.Geometry.Circle.HarmonicCircleMass
public import DiskCovering.Geometry.Basic.Projection
public import DiskCovering.Proof.StrictCompetitor

@[expose] public section

/-!
Continuous reduction for coarse disk obstructions. Distances in this file
are measured in units of the covering radius. The final bridge uses the
original unit target and its small-disk radius.
-/

namespace DiskCovering.Proof.Obstruction.TwoCircleObstruction
open Geometry.Basic (covers_radialProjection length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle radialProjection radialProjection_inUnitDisk sqNorm sqNorm_scale unitDisk_iff vadd vsmul vsub)

open Geometry.UnitDiskVoronoi Geometry.Wheel.PolarChordDistance Geometry.Wheel.RelativeBoundaryAngle
open scoped BigOperators
noncomputable section

def ClosedCover {n : ℕ} (c : Fin n → Point) (R : ℝ) : Prop :=
  ∀ p, length p ≤ R → ∃ i, length (vsub p (c i)) ≤ 1

def outer {n : ℕ} (c : Fin n → Point) (R : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => R - 1 ≤ length (c i)

@[simp] theorem mem_outer {n : ℕ} {c : Fin n → Point} {R : ℝ} {i : Fin n} :
    i ∈ outer c R ↔ R - 1 ≤ length (c i) := by simp [outer]

theorem length_scale (a : ℝ) (p : Point) : length (vsmul a p) = |a| * length p := by
  unfold length
  rw [sqNorm_scale, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

private theorem norm_triangle (p q : Point) :
    length p ≤ length (vsub p q) + length q := by
  have h := length_vsub_triangle p q (0, 0)
  convert h using 2 <;> simp [vsub]

private theorem norm_add (p q : Point) :
    length (vadd p q) ≤ length p + length q := by
  have h := norm_triangle (vadd p q) p
  have he : vsub (vadd p q) p = q := by
    apply Prod.ext <;> simp [vsub, vadd]
  rw [he, add_comm] at h
  exact h

private theorem length_origin : length (0, 0) = 0 := by
  norm_num [length, sqNorm]

theorem scaled_projected_cover {n : ℕ} {c : Fin n → Point} {R r : ℝ}
    (hR : 0 < R) (hr : r ≤ R⁻¹) (hc : covers n c r) :
    let d := fun i => vsmul R (radialProjection (c i))
    ClosedCover d R ∧ ∀ i, length (d i) ≤ R := by
  dsimp
  have hproj := covers_radialProjection hc
  constructor
  · intro p hp
    let x := vsmul R⁻¹ p
    have hx : inUnitDisk x := by
      apply (unitDisk_iff _).mpr
      have hxLen : length x ≤ 1 := by
        rw [length_scale, abs_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul]
        exact (div_le_one hR).mpr hp
      rw [← length_sq]
      nlinarith [length_nonneg x]
    obtain ⟨i, hi⟩ := hproj.2 x hx
    have hnear := length_le_of_sq_le (p := vsub x (radialProjection (c i))) hc.1 hi
    have heq : vsub p (vsmul R (radialProjection (c i))) =
        vsmul R (vsub x (radialProjection (c i))) := by
      apply Prod.ext <;> simp [x, vsub, vsmul, mul_sub, hR.ne']
    refine ⟨i, ?_⟩
    rw [heq, length_scale, abs_of_pos hR]
    calc
      _ ≤ R * r := mul_le_mul_of_nonneg_left hnear hR.le
      _ ≤ 1 := by simpa [hR.ne'] using mul_le_mul_of_nonneg_left hr hR.le
  · intro i
    rw [length_scale, abs_of_pos hR]
    have hp := (unitDisk_iff _).mp (radialProjection_inUnitDisk (c i))
    simpa using mul_le_mul_of_nonneg_left (length_le_of_sq_le zero_le_one (by simpa using hp : sqNorm (radialProjection (c i)) ≤ (1 : ℝ)^2)) hR.le

/-- Padding leaves each original covering witness available. -/
theorem cover_pad {m n : ℕ} (hn : n ≤ m) {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) : ∃ d : Fin m → Point, covers m d r := by
  let d : Fin m → Point := fun i => if hi : i.val < n then c ⟨i.val, hi⟩ else (0, 0)
  refine ⟨d, hc.1, ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := hc.2 p hp
  exact ⟨Fin.castLE hn i, by simpa [d, i.isLt] using hi⟩


theorem unit_cover_of_closed {n : ℕ} {c : Fin n → Point} {R : ℝ}
    (hR : 0 < R) (hc : ClosedCover c R) :
    covers n (fun i => vsmul R⁻¹ (c i)) R⁻¹ := by
  refine ⟨inv_nonneg.mpr hR.le, ?_⟩
  intro p hp
  have hpLen : length p ≤ 1 := length_le_of_sq_le zero_le_one
    (by simpa using (unitDisk_iff p).mp hp)
  obtain ⟨i, hi⟩ := hc (vsmul R p) (by
    rw [length_scale, abs_of_pos hR]
    simpa using mul_le_mul_of_nonneg_left hpLen hR.le)
  refine ⟨i, ?_⟩
  have he : vsmul R (vsmul R⁻¹ (c i)) = c i := by
    apply Prod.ext <;> simp [vsmul, hR.ne']
  have hs : sqNorm (vsub (vsmul R p) (c i)) ≤ 1 := by
    rw [← length_sq]
    nlinarith [length_nonneg (vsub (vsmul R p) (c i))]
  change sqDist (vsmul R p) (c i) ≤ 1 at hs
  rw [← he, Geometry.CentralPatch.DiskRayCone.sqDist_smul] at hs
  rw [mul_comm] at hs
  have hsq := (le_div_iff₀ (sq_pos_of_pos hR)).mpr hs
  simpa [inv_pow, one_div] using hsq

theorem not_closed_of_projected {n : ℕ} {R : ℝ} (hR : 0 < R)
    (h : ∀ c : Fin n → Point, ClosedCover c R → (∀ i, length (c i) ≤ R) → False)
    (c : Fin n → Point) (hc : ClosedCover c R) : False := by
  obtain ⟨hp, hn⟩ := scaled_projected_cover hR le_rfl (unit_cover_of_closed hR hc)
  exact h _ hp hn

theorem noStrictCover_of_projected {n : ℕ} {R : ℝ} (hR : 0 < R)
    (h : ∀ c : Fin n → Point, ClosedCover c R → (∀ i, length (c i) ≤ R) → False) :
    NoStrictCover n R⁻¹ := by
  intro c r hc hr
  obtain ⟨hp, hn⟩ := scaled_projected_cover hR hr.le hc
  exact h _ hp hn


def cosine (q d : ℝ) : ℝ := (d ^ 2 + q ^ 2 - 1) / (2 * d * q)

def halfAngle (q d : ℝ) : ℝ := Real.arccos (cosine q d)

theorem angle_nonneg (q d : ℝ) : 0 ≤ halfAngle q d := Real.arccos_nonneg _

theorem sum_halfAngle {n : ℕ} {c : Fin n → Point} {q : ℝ}
    (s : Finset (Fin n)) (hq : 0 < q)
    (hc : ∀ i ∈ s, 0 < length (c i))
    (hcover : ∀ p, length p = q → ∃ i ∈ s, length (vsub p (c i)) ≤ 1) :
    Real.pi ≤ ∑ i ∈ s, halfAngle q (length (c i)) := by
  classical
  have h := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths (fun i : s => c i) q 1 hq
    (fun i => hc _ i.property) (fun p hp => by
      have hlen : length p = q := by nlinarith [length_sq p, length_nonneg p]
      obtain ⟨i, hi, hd⟩ := hcover p hlen
      refine ⟨⟨i, hi⟩, ?_⟩
      change sqNorm (vsub p (c i)) ≤ (1 : ℝ)^2
      rw [← length_sq]
      nlinarith [length_nonneg (vsub p (c i))])
  have he (d : ℝ) : Geometry.Circle.CircleDiskCapacity.width q 1 d = halfAngle q d / Real.pi := by
    simp [Geometry.Circle.CircleDiskCapacity.width, halfAngle, cosine]
  simp only [he, ← Finset.sum_div] at h
  have hp := (le_div_iff₀ Real.pi_pos).mp h
  rw [one_mul] at hp
  rw [← Finset.sum_attach s]
  exact hp

theorem boundary_budget {n : ℕ} {c : Fin n → Point} {R : ℝ}
    (hR : 1 < R) (hc : ClosedCover c R) :
    Real.pi ≤ ∑ i ∈ outer c R, halfAngle R (length (c i)) := by
  apply sum_halfAngle _ (by linarith) (fun i hi => by
    have := mem_outer.mp hi
    linarith)
  intro p hp
  obtain ⟨i, hi⟩ := hc p hp.le
  exact ⟨i, mem_outer.mpr (by linarith [norm_triangle p (c i)]), hi⟩

theorem outer_card_gt {n m : ℕ} {c : Fin n → Point} {R a : ℝ}
    (hR : 1 < R) (hc : ClosedCover c R) (ha : 0 ≤ a) (hm : (m : ℝ) * a < Real.pi)
    (hangle : ∀ d, 0 < d → halfAngle R d ≤ a) :
    m < (outer c R).card := by
  classical
  by_contra! h
  have hsum : (∑ i ∈ outer c R, halfAngle R (length (c i))) ≤
      ((outer c R).card : ℝ) * a := by
    simpa using Finset.sum_le_sum (s := outer c R) (fun i hi =>
      hangle (length (c i)) (by have := mem_outer.mp hi; linarith))
  have hcard : ((outer c R).card : ℝ) ≤ m := by exact_mod_cast h
  exact (not_le_of_gt hm) ((boundary_budget hR hc).trans
    (hsum.trans (mul_le_mul_of_nonneg_right hcard ha)))


theorem outer_card_lt {n : ℕ} {c : Fin n → Point} {R : ℝ}
    (hR : 2 < R) (hc : ClosedCover c R) : (outer c R).card < n := by
  classical
  obtain ⟨j, hj⟩ := hc (0, 0) (by rw [length_origin]; linarith)
  have hz : length (c j) ≤ 1 := by
    rw [length_vsub_swap] at hj
    simpa [vsub] using hj
  have hsub : outer c R ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
    intro he
    have h := mem_outer.mp (show j ∈ outer c R by rw [he]; exact Finset.mem_univ _)
    linarith
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hsub

theorem inner_unique {n : ℕ} {c : Fin n → Point} {R : ℝ}
    (hs : (outer c R).card + 1 = n) :
    ∃ j : Fin n, ∀ i, i ∉ outer c R ↔ i = j := by
  classical
  let s := Finset.univ \ outer c R
  have hs' : s.card = 1 := by
    dsimp [s]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hs'
  refine ⟨j, fun i => ?_⟩
  have hm : i ∈ s ↔ i ∉ outer c R := by simp [s]
  rw [← hm, hj, Finset.mem_singleton]

private theorem central_cover {n : ℕ} {c : Fin n → Point} {R : ℝ} {j : Fin n}
    (hc : ClosedCover c R) (hj : ∀ i, i ∉ outer c R ↔ i = j)
    {p : Point} (hp : length p < R - 2) : length (vsub p (c j)) ≤ 1 := by
  obtain ⟨i, hi⟩ := hc p (by linarith)
  have hor : i ∉ outer c R := by
    intro h
    have hfar := mem_outer.mp h
    have ht := norm_triangle (c i) p
    rw [length_vsub_swap (c i) p] at ht
    linarith
  rwa [(hj i).mp hor] at hi

theorem inner_length {n : ℕ} {c : Fin n → Point} {R : ℝ} {j : Fin n}
    (hR : R ≤ 3) (hc : ClosedCover c R) (hj : ∀ i, i ∉ outer c R ↔ i = j) :
    length (c j) ≤ 3 - R := by
  by_cases hsmall : R ≤ 2
  · have hX := not_le.mp ((hj j).mpr rfl ∘ mem_outer.mpr)
    linarith
  by_contra! h
  have hx : 0 < length (c j) := by linarith
  obtain ⟨u, hu, hu'⟩ := exists_between (show max 0 (1 - length (c j)) < R - 2 by
    exact max_lt (by linarith) (by linarith))
  let p := vsmul (-u / length (c j)) (c j)
  have hu0 : 0 < u := (le_max_left _ _).trans_lt hu
  have hp : length p = u := by
    simp [p, length_scale, abs_div, abs_of_pos hu0, abs_of_pos hx, hx.ne']
  have hv : vsub p (c j) = vsmul (-u / length (c j) - 1) (c j) := by
    apply Prod.ext <;> dsimp [p, vsub, vsmul] <;> ring
  have hvlen : length (vsub p (c j)) = u + length (c j) := by
    rw [hv, length_scale, abs_of_nonpos (by
      have := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu0.le) hx.le
      linarith)]
    field_simp [hx.ne']
    ring
  have hn := central_cover hc hj (show length p < R - 2 by rwa [hp])
  linarith [le_max_right 0 (1 - length (c j)), hvlen]

theorem inner_circle_cover {n : ℕ} {c : Fin n → Point} {R : ℝ} {j : Fin n}
    (hR : 2 < R) (hc : ClosedCover c R) (hj : ∀ i, i ∉ outer c R ↔ i = j)
    {p : Point} (hp : length p = 1) :
    ∃ i ∈ outer c R, length (vsub p (vsub (c i) (c j))) ≤ 1 := by
  have hX1 : length (c j) ≤ 1 := by
    have hz := central_cover hc hj (p := (0, 0)) (by rw [length_origin]; linarith)
    rw [length_vsub_swap] at hz
    simpa [vsub] using hz
  let f : ℝ → Point := fun t => vadd (c j) (vsmul t p)
  let s : Set ℝ := ⋃ i : ↥(outer c R), {t | sqDist (f t) (c i) ≤ 1}
  have hs : IsClosed s := by
    apply isClosed_iUnion_of_finite
    intro i
    exact isClosed_le (by dsimp [f, vadd, vsmul, sqDist]; fun_prop) continuous_const
  have hsub : Set.Ioo 1 (R - 1) ⊆ s := by
    intro t ht
    have hft : length (f t) ≤ R := by
      have h := norm_add (c j) (vsmul t p)
      rw [length_scale, abs_of_pos (by linarith [ht.1]), hp, mul_one] at h
      linarith [ht.2]
    obtain ⟨i, hi⟩ := hc _ hft
    have hne : i ≠ j := by
      intro hij
      rw [hij] at hi
      have he : vsub (f t) (c j) = vsmul t p := by
        apply Prod.ext <;> simp [f, vadd, vsub, vsmul]
      rw [he, length_scale, abs_of_pos (by linarith [ht.1]), hp, mul_one] at hi
      linarith [ht.1]
    have hm : i ∈ outer c R := not_not.mp (fun hn => hne ((hj i).mp hn))
    apply Set.mem_iUnion.mpr
    refine ⟨⟨i, hm⟩, ?_⟩
    change sqDist (f t) (c i) ≤ 1
    change sqNorm (vsub (f t) (c i)) ≤ 1
    rw [← length_sq]
    nlinarith [length_nonneg (vsub (f t) (c i))]
  have h1 : (1 : ℝ) ∈ closure (Set.Ioo 1 (R - 1)) := by
    rw [closure_Ioo (by linarith : (1 : ℝ) ≠ R - 1)]
    exact ⟨le_rfl, by linarith⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (closure_minimal hsub hs h1)
  have he : vsub (f 1) (c i) = vsub p (vsub (c i) (c j)) := by
    apply Prod.ext <;> dsimp [f, vadd, vsub, vsmul] <;> ring
  refine ⟨i, i.property, ?_⟩
  rw [← he]
  apply length_le_of_sq_le zero_le_one
  change sqDist (f 1) (c i) ≤ (1 : ℝ)^2
  simpa using hi

theorem difference_bounds (p q : Point) :
    |length p - length (vsub p q)| ≤ length q := by
  apply abs_le.mpr
  have h := norm_triangle p q
  have h' := norm_triangle (vsub p q) p
  have he : vsub (vsub p q) p = vsub (0, 0) q := by
    apply Prod.ext <;> dsimp [vsub] <;> ring
  rw [he] at h'
  have hz : length (vsub (0, 0) q) = length q := by
    rw [length_vsub_swap]
    simp [vsub]
  rw [hz] at h'
  constructor <;> linarith

theorem weighted_inner_budget {n : ℕ} {c : Fin n → Point} {R : ℝ} {j : Fin n}
    {b C E : ℝ} (hR : 2 < R) (hR' : R ≤ 3) (hc : ClosedCover c R)
    (hj : ∀ i, i ∉ outer c R ↔ i = j)
    (hC : 0 < C) (hE : 3 - R ≤ E)
    (hdens : 0 ≤ Geometry.Circle.HarmonicCircleMass.densityMinimum b C E) :
    Real.pi ≤ ∑ i ∈ outer c R,
      Geometry.Circle.HarmonicCircleMass.capMass b C (length (c i))
        (length (vsub (c i) (c j))) (sqNorm (c j)) := by
  have hX := (inner_length hR' hc hj).trans hE
  have hE0 : 0 ≤ E := (length_nonneg (c j)).trans hX
  let d := fun i => vsub (c i) (c j)
  have hd : ∀ i ∈ outer c R, 0 < length (d i) := by
    intro i hi
    have hdiff := (abs_le.mp (difference_bounds (c i) (c j))).2
    have hfar := mem_outer.mp hi
    have hclose := inner_length hR' hc hj
    dsimp [d]
    linarith
  let F := Geometry.Circle.HarmonicCircleMass.primitive b C (c j)
  have hmF : Monotone F := Geometry.Circle.HarmonicCircleMass.primitive_monotone hC hE0
    (by nlinarith [length_sq (c j), length_nonneg (c j)]) hdens
  let a := fun i => Real.arccos (length (d i) / 2)
  have hf := Geometry.Circle.WeightedCircularCaps.pi_le_sum_halfMass (outer c R)
    (fun i => Geometry.CentralPatch.DiskRayCone.phase (d i)) a F hmF
    (Geometry.Circle.HarmonicCircleMass.primitive_period b C (c j))
    (fun i _ => ⟨(Geometry.CentralPatch.DiskRayCone.phase_mem (d i)).1, (Geometry.CentralPatch.DiskRayCone.phase_mem (d i)).2.le⟩)
    (fun i _ => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩) (by
      intro θ _ _
      let t := θ / (2 * Real.pi)
      let p := boundaryPoint t
      have hp : length p = 1 := by
        unfold p length
        rw [boundaryPoint_sqNorm, Real.sqrt_one]
      obtain ⟨i, hi, hdist⟩ := inner_circle_cover hR hc hj hp
      have hsq : sqDist (vsmul 1 (boundaryPoint t)) (d i) ≤ (1 : ℝ) ^ 2 := by
        have he : vsmul 1 (boundaryPoint t) = p := by
          apply Prod.ext <;> simp [p, vsmul]
        rw [he]
        change sqNorm (vsub p (d i)) ≤ (1 : ℝ)^2
        rw [← length_sq]
        nlinarith [length_nonneg (vsub p (d i))]
      obtain ⟨z, hz⟩ := Geometry.Circle.CircleDiskCapacity.disk_footprint zero_lt_one (hd i hi) hsq
      have hcos : Geometry.Circle.CircleDiskCapacity.width 1 1 (length (d i)) = a i / Real.pi := by
        unfold Geometry.Circle.CircleDiskCapacity.width a
        congr 2
        field_simp [(hd i hi).ne']
        ring
      refine ⟨i, hi, z, ?_⟩
      rw [hcos] at hz
      have hπ : 0 < 2 * Real.pi := by positivity
      have harg : 2 * Real.pi * (t - Geometry.CentralPatch.DiskRayCone.center (d i) - (z : ℝ)) =
          θ - (Geometry.CentralPatch.DiskRayCone.phase (d i) + (z : ℝ) * (2 * Real.pi)) := by
        dsimp [t, Geometry.CentralPatch.DiskRayCone.center]
        field_simp [Real.pi_ne_zero]
        ring
      rw [← harg, abs_mul, abs_of_pos hπ]
      calc
        _ ≤ 2 * Real.pi * (a i / Real.pi / 2) := mul_le_mul_of_nonneg_left hz hπ.le
        _ = a i := by field_simp [Real.pi_ne_zero])

  refine hf.trans_eq (Finset.sum_congr rfl (fun i hi => ?_))
  by_cases hs : length (d i) ≤ 2
  · exact (Geometry.Circle.HarmonicCircleMass.capMass_eq_halfMass (hd i hi)
      (Geometry.CentralPatch.DiskRayCone.phase_rep _ (hd i hi)) hs).symm
  · have ha : a i = 0 := Real.arccos_of_one_le (by linarith)
    rw [ha, add_zero, sub_zero, sub_self, zero_div,
      Geometry.Circle.HarmonicCircleMass.capMass_zero (le_of_not_ge hs)]

end
end DiskCovering.Proof.Obstruction.TwoCircleObstruction

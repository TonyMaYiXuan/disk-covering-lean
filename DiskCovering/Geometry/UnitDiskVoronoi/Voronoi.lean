module

public import DiskCovering.Geometry.Circle.CircularCap

@[expose] public section

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Circle (CircularCap exists_blend_of_chord unit_pair_disk_normal_sq_pos)
open DiskCovering.Geometry.Basic (blend blend_distance_difference blend_inUnitDisk blend_linear dot dot_comm dot_le_length_mul length length_le_of_sq_le length_nonneg length_sq sqDist_eq sqDist_pos sqNorm unitDisk_iff vadd)

def VoronoiCell {n : ℕ} (centers : Fin n → Point) (i : Fin n) (p : Point) : Prop :=
  inUnitDisk p ∧ ∀ j, sqDist p (centers i) ≤ sqDist p (centers j)

def StrictNearest {n : ℕ} (centers : Fin n → Point) (i : Fin n) (p : Point) : Prop :=
  inUnitDisk p ∧ ∀ j, j ≠ i → sqDist p (centers i) < sqDist p (centers j)

def PrivateWitnesses {n : ℕ} (centers : Fin n → Point) (r : ℝ) : Prop :=
  ∀ i, ∃ p, inUnitDisk p ∧ sqDist p (centers i) ≤ r^2 ∧
    ∀ j, j ≠ i → r^2 < sqDist p (centers j)

theorem private_centers_injective {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : PrivateWitnesses c r) : Function.Injective c := by
  intro i j hij
  by_contra hne
  obtain ⟨p, _, hi, ho⟩ := h i
  have hj := ho j (Ne.symm hne)
  rw [← hij] at hj
  linarith

theorem private_point_cell {n : ℕ} {c : Fin n → Point} {r : ℝ} {i : Fin n} {p : Point}
    (hp : inUnitDisk p) (hi : sqDist p (c i) ≤ r^2)
    (ho : ∀ j, j ≠ i → r^2 < sqDist p (c j)) : VoronoiCell c i p := by
  refine ⟨hp, ?_⟩
  intro j
  by_cases he : j = i
  · simp [he]
  · exact hi.trans (le_of_lt (ho j he))

theorem cell_distance_le {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) {i : Fin n} {p : Point} (hp : VoronoiCell c i p) :
    sqDist p (c i) ≤ r^2 := by
  obtain ⟨j, hj⟩ := hc.2 p hp.1
  exact (hp.2 j).trans hj

/-- A center within radius `r < 1/2` of the origin cannot also be within
radius `r` of a point on the unit circle. -/
theorem center_cannot_cover_origin_and_unit_point {p c : Point} {r : ℝ}
    (hp : sqNorm p = 1) (hcenter : sqNorm c ≤ r^2)
    (hpoint : sqDist p c ≤ r^2) (hr : 0 ≤ r) (hhalf : 2*r < 1) : False := by
  have hlenP : length p = 1 := by
    have hs := length_sq p
    have hn := length_nonneg p
    nlinarith
  have hlenC : length c ≤ r := length_le_of_sq_le hr hcenter
  have hgap : r < 1-length c := by linarith
  have hsum : 0 < 1-length c+r := by linarith
  have hprod := mul_pos (sub_pos.mpr hgap) hsum
  have hsq : r^2 < (1-length c)^2 := by nlinarith
  have hformula : sqDist p c = 1+length c^2-2*dot p c := by
    rw [sqDist_eq, hp, ← length_sq c]
  have hdot := dot_le_length_mul p c
  rw [hlenP, one_mul] at hdot
  have hdist : (1-length c)^2 ≤ sqDist p c := by
    rw [hformula]
    nlinarith
  nlinarith

/-- Every nonempty finite cover of radius below one half has a Voronoi cell
that misses the unit circle: the cell containing the origin. -/
theorem exists_voronoi_cell_missing_unit_boundary {n : ℕ} [NeZero n]
    (c : Fin n → Point) {r : ℝ} (hc : covers n c r) (hhalf : 2*r < 1) :
    ∃ i, ∀ p, sqNorm p = 1 → ¬ VoronoiCell c i p := by
  classical
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun j => sqDist (0,0) (c j)) Finset.univ_nonempty
  have hi : VoronoiCell c i (0,0) := by
    refine ⟨by norm_num [inUnitDisk, sqDist], ?_⟩
    intro j
    exact hmin j (Finset.mem_univ j)
  have hcenter : sqNorm (c i) ≤ r^2 := by
    simpa [sqDist, sqNorm] using cell_distance_le hc hi
  refine ⟨i, ?_⟩
  intro p hp hpCell
  exact center_cannot_cover_origin_and_unit_point hp hcenter
    (cell_distance_le hc hpCell) hc.1 hhalf

/-- The number of Voronoi cells touching the unit circle is strictly smaller
than the number of centers when the covering radius is below one half. -/
noncomputable def unitBoundaryCells {n : ℕ} (c : Fin n → Point) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => ∃ p, sqNorm p = 1 ∧ VoronoiCell c i p)

theorem unitBoundaryCells_card_lt {n : ℕ} [NeZero n] (c : Fin n → Point)
    {r : ℝ} (hc : covers n c r) (hhalf : 2*r < 1) :
    (unitBoundaryCells c).card < n := by
  classical
  obtain ⟨i, hi⟩ := exists_voronoi_cell_missing_unit_boundary c hc hhalf
  have hproper : unitBoundaryCells c ⊂ (Finset.univ : Finset (Fin n)) := by
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · exact Finset.subset_univ _
    · intro heq
      have hmem : i ∈ unitBoundaryCells c := by
        rw [heq]
        simp
      simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ,
        true_and] at hmem
      rcases hmem with ⟨p, hp, hcell⟩
      exact hi p hp hcell
  simpa using Finset.card_lt_card hproper

/-! The next convex-cell facts require irredundancy: every center has a private
point, so no cell can disappear under a generic perturbation argument. -/

theorem closest_cell_exists {n : ℕ} [NeZero n] (c : Fin n → Point)
    (p : Point) (hp : inUnitDisk p) : ∃ i, VoronoiCell c i p := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => sqDist p (c j)) Finset.univ_nonempty
  exact ⟨i, hp, fun j => hi j (Finset.mem_univ j)⟩

theorem cell_blend {n : ℕ} {c : Fin n → Point} {i : Fin n} {p q : Point} {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hp : VoronoiCell c i p) (hq : VoronoiCell c i q) :
    VoronoiCell c i (blend a p q) := by
  refine ⟨blend_inUnitDisk ha ha1 hp.1 hq.1, ?_⟩
  intro j
  have he := blend_distance_difference a p q (c i) (c j)
  have hl := mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr (hp.2 j))
  have hr := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha1) (sub_nonpos.mpr (hq.2 j))
  linarith

theorem strict_cell_blend {n : ℕ} {c : Fin n → Point} {i : Fin n} {p q : Point} {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hp : StrictNearest c i p) (hq : VoronoiCell c i q) :
    StrictNearest c i (blend a p q) := by
  refine ⟨blend_inUnitDisk (le_of_lt ha) ha1 hp.1 hq.1, ?_⟩
  intro j hji
  have he := blend_distance_difference a p q (c i) (c j)
  have hl := mul_neg_of_pos_of_neg ha (sub_neg.mpr (hp.2 j hji))
  have hr := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha1) (sub_nonpos.mpr (hq.2 j))
  linarith

theorem center_strict_nearest {n : ℕ} {c : Fin n → Point} (hinj : Function.Injective c)
    (hunit : ∀ i, inUnitDisk (c i)) (i : Fin n) : StrictNearest c i (c i) := by
  refine ⟨hunit i, ?_⟩
  intro j hji
  have he : c i ≠ c j := fun hij => hji (hinj hij).symm
  simpa [sqDist] using sqDist_pos he

theorem positive_small_blend {u v : ℝ} (hv : 0 < v) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < a*u+(1-a)*v := by
  let D := v+|u-v|+1
  have hD : 0 < D := by dsimp [D]; have := abs_nonneg (u-v); linarith
  let a := v/(2*D)
  have ha : 0 < a := div_pos hv (by positivity)
  have hc : a*(2*D) = v := by dsimp [a]; field_simp
  have had : a*D = v/2 := by nlinarith
  have h1 : a ≤ 1 := by
    have hl : v ≤ 2*D := by dsimp [D]; have := abs_nonneg (u-v); linarith
    exact (div_le_iff₀ (by positivity : 0 < 2*D)).mpr (by simpa using hl)
  have he : |u-v| ≤ D := by dsimp [D]; linarith
  have hab := mul_le_mul_of_nonneg_left he (le_of_lt ha)
  have hb := mul_le_mul_of_nonneg_left (neg_abs_le (u-v)) (le_of_lt ha)
  refine ⟨a, ha, h1, ?_⟩
  nlinarith

theorem positive_to_negative_zero {u v : ℝ} (hu : 0 < u) (hv : v < 0) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a*u+(1-a)*v = 0 := by
  have hd : 0 < u-v := by linarith
  let a := -v/(u-v)
  have ha : 0 < a := div_pos (neg_pos.mpr hv) hd
  have h1 : a < 1 := (div_lt_iff₀ hd).mpr (by linarith)
  have he : a*(u-v) = -v := by dsimp [a]; field_simp
  exact ⟨a, ha, h1, by nlinarith⟩

/-- The precise no-return property needed by the covering reduction: if a
cell meets two unit boundary points, it contains their entire short cap.
Irredundancy is represented by actual private points, and cannot be dropped. -/
theorem irredundant_cell_contains_cap {n : ℕ} [NeZero n] {c : Fin n → Point} {r : ℝ}
    (hcover : covers n c r) (hprivate : PrivateWitnesses c r)
    (hcenters : ∀ i, inUnitDisk (c i)) (hsmall : r^2 < 1)
    (i : Fin n) (a b : Point) (ha : sqNorm a = 1) (hb : sqNorm b = 1)
    (hai : VoronoiCell c i a) (hbi : VoronoiCell c i b) :
    ∀ x, CircularCap a b x → VoronoiCell c i x := by
  intro x hx
  have hca := cell_distance_le hcover hai
  have hcb := cell_distance_le hcover hbi
  let N := vadd a b
  let L := dot N a
  let side p := dot N p-L
  have hn := unit_pair_disk_normal_sq_pos ha hb hsmall hca hcb
  by_cases hab : a = b
  · subst b
    have hx1 := (unitDisk_iff x).mp hx.1
    have hd : 1 ≤ dot a x := by
      have hh := hx.2
      dsimp [dot, vadd, sqNorm] at hh ha
      dsimp [dot]
      nlinarith
    have hz : sqDist x a ≤ 0 := by rw [sqDist_eq, ha, dot_comm x a]; linarith
    have hxa : x = a := by
      by_contra he
      have := sqDist_pos he
      linarith
    simpa [hxa] using hai
  · by_contra hnot
    have hs : 0 < side x := by
      have hge : 0 ≤ side x := sub_nonneg.mpr hx.2
      by_contra! hh
      have he : dot N x = L := by dsimp [side] at hh hge; linarith
      obtain ⟨t, ht0, ht1, hxt⟩ := exists_blend_of_chord ha hb hab hn hx.1 he
      exact hnot (hxt ▸ cell_blend ht0 ht1 hai hbi)
    obtain ⟨j, hj⟩ := closest_cell_exists c x hx.1
    have hji : j ≠ i := by intro he; subst j; exact hnot hj
    have hstrict := center_strict_nearest (private_centers_injective hprivate) hcenters j
    obtain ⟨t, ht, ht1, hpositive⟩ := positive_small_blend (u := side (c j)) hs
    let y := blend t (c j) x
    have hy : StrictNearest c j y := strict_cell_blend ht ht1 hstrict hj
    have hsy : 0 < side y := by
      have he := blend_linear t (c j) x N
      dsimp [y, side] at *
      nlinarith
    have all_side : ∀ z, VoronoiCell c j z → 0 ≤ side z := by
      intro z hz
      by_contra! hsnegative
      obtain ⟨u, hu0, hu1, he⟩ := positive_to_negative_zero hsy hsnegative
      let w := blend u y z
      have hw := strict_cell_blend hu0 (le_of_lt hu1) hy hz
      have hline : dot N w = L := by
        have hl := blend_linear u y z N
        dsimp [w, side] at *
        nlinarith
      obtain ⟨v, hv0, hv1, hwv⟩ := exists_blend_of_chord ha hb hab hn hw.1 hline
      have hwi : VoronoiCell c i w := by
        change VoronoiCell c i (blend u y z)
        rw [hwv]
        exact cell_blend hv0 hv1 hai hbi
      have hcomp := hw.2 i (Ne.symm hji)
      have hcomp' := hwi.2 j
      linarith
    obtain ⟨p, hp, hpr, hothers⟩ := hprivate j
    have hpj := private_point_cell hp hpr hothers
    have hpcap : CircularCap a b p :=
      ⟨hp, by have := all_side p hpj; dsimp [side] at this; linarith⟩
    have hd := Circle.CircularCap.distance_le ha hb hsmall hca hcb hpcap
    have ho := hothers i (Ne.symm hji)
    linarith

end DiskCovering.Geometry.UnitDiskVoronoi

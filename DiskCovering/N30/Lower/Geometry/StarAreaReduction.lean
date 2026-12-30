module

public import DiskCovering.N30.Lower.Residual.Interface
public import DiskCovering.N30.Lower.Geometry.GraphTopology
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
public import DiskCovering.Geometry.UnitDiskVoronoi.DirectedBoundary
public import DiskCovering.N30.Lower.Candidate.Angles.VoronoiExit

@[expose] public section

/-!
Star-area reductions retiring minimal-count hypotheses and candidate-exit glue:
- **Lemma 2A**: `+2(s - 1) A0` excess for attached cap polygons with `s ≥ 2`
  interior sites vs `s = 1`, closing all `s ≥ 2` open-chain branches from `s = 1`.
- **Lemma 2B**: Complete geometric proof using only no-separating-triangles
  that an adjacent `deg = 4` deep pair creates 10 pairwise-distinct faces whose
  combined area deficit is at least `(10 A0 - 4 C1) ρ² > (438838/10⁵) ρ²`,
  exceeding every global deficit cap `D_upper ≤ 4`.
- **Shifted Candidate Exit**: cyclic-shift wrapper around
  `Candidate.Angles.complete_angle_cech_exit` aligning any rotated 16-owner
  embedding directly to the candidate-exit lower bound `radius ≤ D.rho`.
-/

namespace DiskCovering.N30.Lower.Geometry.StarAreaReduction
open DiskCovering.N30.Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Geometry.GraphTopology
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (cross dot dot_le_length_mul length length_nonneg length_sq length_vsub_swap sqNorm sqNorm_nonneg vsub)
open DiskCovering.Geometry.Basic.VectorAngle (angle_mem_Icc)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.CentralPatch.CentralBarrier (deepSites)
open DiskCovering.N30.Lower.Candidate.Angles
open DiskCovering.N30.Lower.Candidate.Stress
open DiskCovering.N30.Lower.Candidate.Bernstein
open scoped BigOperators Classical

noncomputable section

/-- Equilateral triangle area constant `A0 = 3√3 / 4`. -/
abbrev A0 : ℝ := VoronoiStarArea.A

/-- Certified single-edge external face constant `C1 = 4301 / 2000`. -/
def C1 : ℝ := 4301 / 2000

theorem sqrt_three_bounds : (1732050 / 10 ^ 6 : ℝ) < Real.sqrt 3 ∧
    Real.sqrt 3 < (1732051 / 10 ^ 6 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

theorem A0_bounds : (1299037 / 10 ^ 6 : ℝ) < A0 ∧ A0 < (1299039 / 10 ^ 6 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := sqrt_three_bounds
  unfold A0 VoronoiStarArea.A
  constructor <;> linarith

theorem A0_pos : (0 : ℝ) < A0 :=
  lt_trans (by norm_num) A0_bounds.1

/-- Every individual Voronoi face has area at most `A0 * r²`. -/
theorem face_area_le_A0 {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hn : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover c r)
    (f : VoronoiFace c) :
    VoronoiStarArea.area f ≤ A0 * r ^ 2 := by
  let z := f.labels 0
  let fi : IncidentFace c z := ⟨f, f.labels_mem 0⟩
  have h1 := (area_at_site hn fi).trans (one_triangle hn fi)
  have hsup := supporting (a := Real.pi / 3) (x := faceAngle fi)
    ⟨by positivity, le_rfl⟩ (angle_mem_Icc _ _)
  have hslope : VoronoiStarArea.slope (Real.pi / 3) = 0 := by
    unfold VoronoiStarArea.slope
    rw [Real.cos_pi_div_three]
    norm_num
  have hheight : height (Real.pi / 3) = A0 := by
    unfold height A0 VoronoiStarArea.A
    rw [Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  rw [hslope, hheight, zero_mul, add_zero] at hsup
  change VoronoiStarArea.area f ≤ r ^ 2 * height (faceAngle fi) at h1
  nlinarith [sq_nonneg r]

theorem face_deficit_nonneg {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hn : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover c r)
    (f : VoronoiFace c) :
    0 ≤ A0 * r ^ 2 - VoronoiStarArea.area f :=
  sub_nonneg.mpr (face_area_le_A0 hn f)

/-! ### Lemma 2A: `+2(s - 1) A0` Monotonicity on Attached Cap Polygons -/

/-- Face-count linear charge of an attached cap with `h` boundary edges and
`s` enclosed interior sites (`F_P = h + 2s`) under zero cut-edge face tax. -/
def capCharge (baseCost : ℝ) (h s : ℕ) : ℝ :=
  ((h + 2 * s : ℕ) : ℝ) * A0 + baseCost

/-- **Lemma 2A (exact excess identity)**: increasing enclosed interior count
from `1` to `s ≥ 1` adds exactly `2(s - 1) A0`. -/
theorem lemma_2A_cap_excess (baseCost : ℝ) (h s : ℕ) (hs : 1 ≤ s) :
    capCharge baseCost h s = capCharge baseCost h 1 + 2 * ((s - 1 : ℕ) : ℝ) * A0 := by
  unfold capCharge
  have hnat : h + 2 * s = (h + 2 * 1) + 2 * (s - 1) := by omega
  rw [hnat]
  push_cast
  ring

/-- **Lemma 2A (`s ≥ 2` monotonicity)**: any cap with `s ≥ 2` interior sites
exceeds the `s = 1` charge by at least `2 A0`. -/
theorem lemma_2A_ge_two_excess (baseCost : ℝ) (h s : ℕ) (hs : 2 ≤ s) :
    capCharge baseCost h 1 + 2 * A0 ≤ capCharge baseCost h s := by
  rw [lemma_2A_cap_excess baseCost h s (by omega)]
  have h1 : (1 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ s - 1 by omega)
  nlinarith [A0_pos]

/-- **Lemma 2A (margin transfer)**: if the `s = 1` charge plus `2 A0` beats
the upper bound `b_hi`, then every `s ≥ 2` charge strictly beats `b_hi`. -/
theorem lemma_2A_margin_transfer {baseCost b_hi : ℝ} {h s : ℕ} (hs : 2 ≤ s)
    (hm : b_hi < capCharge baseCost h 1 + 2 * A0) :
    b_hi < capCharge baseCost h s :=
  hm.trans_le (lemma_2A_ge_two_excess baseCost h s hs)

/-- **Lemma 2A (geometric face-budget form)**: any `(h + 2s)`-face cap family
has maximum-area budget exceeding an `(h + 2)`-face family by `2(s - 1) A0 r²`. -/
theorem lemma_2A_face_budget {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (S : Finset D.Face) {h s : ℕ} (hs : 1 ≤ s) (hcard : S.card = h + 2 * s) :
    (S.card : ℝ) * (A0 * D.rho ^ 2) =
      ((h + 2 : ℕ) : ℝ) * (A0 * D.rho ^ 2) +
        2 * ((s - 1 : ℕ) : ℝ) * (A0 * D.rho ^ 2) := by
  have hnat : S.card = (h + 2) + 2 * (s - 1) := by omega
  rw [hnat]
  push_cast
  ring

theorem two_mul_A0_gt : (2598074 / 10 ^ 6 : ℝ) < 2 * A0 := by
  linarith [A0_bounds.1]

/-! ### Lemma 2B: Adjacent `deg = 4` Deep Pair 10-Face Area Deficit -/

/-- Exact rational lower bound `10 A0 - 4 C1 > 438838 / 10⁵`. -/
theorem lemma_2B_numeric_constant : (438838 / 10 ^ 5 : ℝ) < 10 * A0 - 4 * C1 := by
  have hsqrt : (17320508 / 10 ^ 7 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  unfold A0 VoronoiStarArea.A C1
  linarith

/-- Sum-of-squares certificate for `x² + x + x √(1 - x²) ≤ C1` on `[0, 1]`. -/
private theorem single_edge_scalar_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 2 + x + x * Real.sqrt (1 - x ^ 2) ≤ C1 := by
  have hrhs : 0 ≤ C1 - x - x ^ 2 := by
    unfold C1
    nlinarith
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hpoly : x ^ 2 * (1 - x ^ 2) ≤ (C1 - x - x ^ 2) ^ 2 := by
    unfold C1
    nlinarith [sq_nonneg (x ^ 2 + x / 2 - 1397 / 1000),
      sq_nonneg (x - 1507 / 1574)]
  have hmul : (x * Real.sqrt (1 - x ^ 2)) ^ 2 ≤ (C1 - x - x ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1x]
    exact hpoly
  have hnn : 0 ≤ x * Real.sqrt (1 - x ^ 2) := mul_nonneg hx0 (Real.sqrt_nonneg _)
  nlinarith

/-- Single-edge external face bound: for any triangle `(a, b, c)` inscribed in
a disk of radius `r`, `|a - b|² / 4 + |orient a b c| / 2 ≤ C1 * r²`. -/
theorem single_edge_external_face_bound {a b c o : Point} {r : ℝ} (hr : 0 < r)
    (ha : sqDist o a = sqDist o b) (hc : sqDist o c = sqDist o a)
    (hrod : sqDist o a ≤ r ^ 2) :
    sqDist a b / 4 + |orient a b c| / 2 ≤ C1 * r ^ 2 := by
  let m : Point := ((a.1 + b.1) / 2, (a.2 + b.2) / 2)
  let u : Point := vsub b a
  let uperp : Point := (-u.2, u.1)
  have hsq_u : sqNorm u = sqDist a b := by dsimp [u, sqNorm, vsub, sqDist]; ring
  have hsq_up : sqNorm uperp = sqDist a b := by
    dsimp [uperp, u, sqNorm, vsub, sqDist]; ring
  have hlen_up : length uperp = length u := by
    unfold length; rw [hsq_up, hsq_u]
  have horth : dot u (vsub o m) = 0 := by
    have hid : 2 * dot u (vsub o m) = sqDist o a - sqDist o b := by
      dsimp [u, m, dot, vsub, sqDist]; ring
    rw [ha, sub_self] at hid
    linarith
  have hpyth : sqNorm (vsub o m) + sqDist a b / 4 = sqDist o a := by
    have hid : 2 * (sqNorm (vsub o m) + sqDist a b / 4) = sqDist o a + sqDist o b := by
      dsimp [m, sqNorm, vsub, sqDist]; ring
    rw [ha] at hid
    linarith
  have hlen_u_le : length u ≤ 2 * r := by
    have h1 : sqDist a b ≤ 4 * r ^ 2 := by nlinarith [sqNorm_nonneg (vsub o m)]
    have h2 : length u ^ 2 ≤ (2 * r) ^ 2 := by rw [length_sq, hsq_u]; linarith
    nlinarith [length_nonneg u]
  have hom_le : length (vsub o m) ≤ Real.sqrt (r ^ 2 - sqDist a b / 4) := by
    unfold length
    exact Real.sqrt_le_sqrt (by linarith)
  have hco_le : length (vsub c o) ≤ r := by
    have hsq : length (vsub c o) ^ 2 = sqDist o c := by
      rw [length_sq]; dsimp [sqNorm, vsub, sqDist]; ring
    nlinarith [length_nonneg (vsub c o)]
  have horient_eq : orient a b c = dot uperp (vsub c o) + dot uperp (vsub o m) := by
    dsimp [orient, cross, uperp, u, m, dot, vsub]; ring
  have habs1 : |dot uperp (vsub c o)| ≤ length u * r := by
    have h1 := dot_le_length_mul uperp (vsub c o)
    have h2 := dot_le_length_mul uperp (vsub o c)
    have hneg : dot uperp (vsub o c) = -dot uperp (vsub c o) := by dsimp [dot, vsub]; ring
    have hlen_swap : length (vsub o c) = length (vsub c o) := length_vsub_swap o c
    rw [hlen_up] at h1 h2
    rw [hneg, hlen_swap] at h2
    have h3 : length u * length (vsub c o) ≤ length u * r :=
      mul_le_mul_of_nonneg_left hco_le (length_nonneg u)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have habs2 : |dot uperp (vsub o m)| ≤ length u * Real.sqrt (r ^ 2 - sqDist a b / 4) := by
    have h1 := dot_le_length_mul uperp (vsub o m)
    have h2 := dot_le_length_mul uperp (vsub m o)
    have hneg : dot uperp (vsub m o) = -dot uperp (vsub o m) := by dsimp [dot, vsub]; ring
    have hlen_swap : length (vsub m o) = length (vsub o m) := length_vsub_swap m o
    rw [hlen_up] at h1 h2
    rw [hneg, hlen_swap] at h2
    have h3 : length u * length (vsub o m) ≤ length u * Real.sqrt (r ^ 2 - sqDist a b / 4) :=
      mul_le_mul_of_nonneg_left hom_le (length_nonneg u)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have horient_le : |orient a b c| ≤
      length u * r + length u * Real.sqrt (r ^ 2 - sqDist a b / 4) := by
    rw [horient_eq]
    exact (abs_add_le _ _).trans (add_le_add habs1 habs2)
  let x : ℝ := length u / (2 * r)
  have hx0 : 0 ≤ x := div_nonneg (length_nonneg u) (by positivity)
  have hx1 : x ≤ 1 := (div_le_one (by positivity)).mpr hlen_u_le
  have hlu_eq : length u = 2 * r * x := by dsimp [x]; field_simp [hr.ne']
  have hsq_eq : sqDist a b = 4 * r ^ 2 * x ^ 2 := by
    rw [← hsq_u, ← length_sq u, hlu_eq]; ring
  have hsqrt_eq : Real.sqrt (r ^ 2 - sqDist a b / 4) = r * Real.sqrt (1 - x ^ 2) := by
    rw [hsq_eq, show r ^ 2 - 4 * r ^ 2 * x ^ 2 / 4 = r ^ 2 * (1 - x ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hscal := single_edge_scalar_bound hx0 hx1
  have hscaled := mul_le_mul_of_nonneg_right hscal (sq_nonneg r)
  rw [hsqrt_eq, hlu_eq] at horient_le
  rw [hsq_eq]
  linarith

/-- For any 4 points, the shoelace quadrilateral area is at most `1/4` of the
sum of its four squared edge lengths. -/
theorem quad_shoelace_le_quarter_sum (p₁ p₂ p₃ p₄ : Point) :
    |cross p₁ p₂ + cross p₂ p₃ + cross p₃ p₄ + cross p₄ p₁| / 2 ≤
      (sqDist p₁ p₂ + sqDist p₂ p₃ + sqDist p₃ p₄ + sqDist p₄ p₁) / 4 := by
  let a := vsub p₂ p₁
  let b := vsub p₃ p₂
  let c := vsub p₄ p₃
  let d := vsub p₁ p₄
  have hid : cross p₁ p₂ + cross p₂ p₃ + cross p₃ p₄ + cross p₄ p₁ =
      cross a b + cross c d := by
    dsimp [a, b, c, d, cross, vsub]; ring
  have h1 : |cross a b| ≤ (sqDist p₁ p₂ + sqDist p₂ p₃) / 2 := by
    dsimp [a, b, cross, vsub, sqDist]
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg (p₂.1 - p₁.1 + (p₃.2 - p₂.2)),
        sq_nonneg (p₂.2 - p₁.2 - (p₃.1 - p₂.1))]
    · nlinarith [sq_nonneg (p₂.1 - p₁.1 - (p₃.2 - p₂.2)),
        sq_nonneg (p₂.2 - p₁.2 + (p₃.1 - p₂.1))]
  have h2 : |cross c d| ≤ (sqDist p₃ p₄ + sqDist p₄ p₁) / 2 := by
    dsimp [c, d, cross, vsub, sqDist]
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg (p₄.1 - p₃.1 + (p₁.2 - p₄.2)),
        sq_nonneg (p₄.2 - p₃.2 - (p₁.1 - p₄.1))]
    · nlinarith [sq_nonneg (p₄.1 - p₃.1 - (p₁.2 - p₄.2)),
        sq_nonneg (p₄.2 - p₃.2 + (p₁.1 - p₄.1))]
  rw [hid]
  have htri := (abs_add_le (cross a b) (cross c d)).trans (add_le_add h1 h2)
  linarith

private theorem face_area_eq_half_abs_orient {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hn : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover c r)
    (f : VoronoiFace c) {a b d : Fin n} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha : a ∈ f.val) (hb : b ∈ f.val) (hd : d ∈ f.val) :
    VoronoiStarArea.area f = |orient (c a) (c b) (c d)| / 2 := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid hn f
  have hAB : (t.a, t.b) ≠ (t.b, t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have hAC : (t.a, t.b) ≠ (t.c, t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have hBC : (t.b, t.c) ≠ (t.c, t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  have harea : VoronoiStarArea.area f = orient (c t.a) (c t.b) (c t.c) / 2 := by
    change (∑ e ∈ directedEdges t, cross (c e.1) (c e.2)) / 2 = _
    simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hAB, hAC, hBC, or_self, not_false_eq_true, Finset.sum_singleton]
    dsimp [orient, cross, vsub]; ring
  have hpos : 0 < orient (c t.a) (c t.b) (c t.c) := positiveTriangle_positive hn f
  have hverts : t.vertices = {a, b, d} :=
    (positiveTriangle_vertices f).trans (face_vertices_of_three hn f hab had hbd ha hb hd)
  have hmem (x : Fin n) (hx : x ∈ t.vertices) : x = a ∨ x = b ∨ x = d := by
    rw [hverts] at hx; simpa using hx
  have hta := hmem t.a (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have htb := hmem t.b (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have htc := hmem t.c (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have hne1 : t.a ≠ t.b := ht.1.1
  have hne2 : t.b ≠ t.c := ht.2.1.1
  have hne3 : t.c ≠ t.a := ht.2.2.1
  have hperm (x y z : Point) (hp : 0 < orient x y z)
      (he : orient x y z = orient (c a) (c b) (c d) ∨
        orient x y z = -orient (c a) (c b) (c d)) :
      orient x y z = |orient (c a) (c b) (c d)| := by
    rcases he with h | h
    · rw [h, abs_of_pos (h ▸ hp)]
    · rw [h, abs_of_neg (by linarith)]
  rw [harea]
  congr 1
  rcases hta with hta | hta | hta <;> rcases htb with htb | htb | htb <;>
    rcases htc with htc | htc | htc
  all_goals simp only [hta, htb, htc] at hne1 hne2 hne3 hpos ⊢
  all_goals try exact (hne1 rfl).elim
  all_goals try exact (hne2 rfl).elim
  all_goals try exact (hne3 rfl).elim
  all_goals exact hperm _ _ _ hpos (by dsimp [orient, cross, vsub]; first | (left; ring1) | (right; ring1))

/-- Helper: in an interior degree-4 star at `z` containing edge `z-y`, the two
faces on `z-y` have third vertices `u ≠ v`, and the remaining two faces at `z`
are `{z, u, w}` and `{z, v, w}` for a unique 4th neighbor `w`. -/
private theorem degree_four_star_structure {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {z y : Fin D.m}
    (hz : z ∈ D.interiorSites) (hzy : VoronoiAdjacent D.center z y)
    (hdeg : (neighbors D.center z).card = 4)
    (fu fv : D.Face) (huv_ne : fu ≠ fv)
    {u v : Fin D.m} (hfu : fu.val = {z, y, u}) (hfv : fv.val = {z, y, v}) :
    ∃ (w : Fin D.m) (gu gv : D.Face),
      w ≠ z ∧ w ≠ y ∧ w ≠ u ∧ w ≠ v ∧
      gu.val = {z, u, w} ∧ gv.val = {z, v, w} ∧
      neighbors D.center z = {y, u, v, w} ∧
      ∀ f : D.Face, z ∈ f.val → f = fu ∨ f = fv ∨ f = gu ∨ f = gv := by
  have hzy_ne : z ≠ y := hzy.1
  have hzu_ne : z ≠ u := by
    intro h; subst h
    have hcard := fu.card; rw [hfu] at hcard
    have : ({z, y, z} : Finset (Fin D.m)).card ≤ 2 := by
      rw [show ({z, y, z} : Finset (Fin D.m)) = {z, y} by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
      exact Finset.card_le_two
    omega
  have hzv_ne : z ≠ v := by
    intro h; subst h
    have hcard := fv.card; rw [hfv] at hcard
    have : ({z, y, z} : Finset (Fin D.m)).card ≤ 2 := by
      rw [show ({z, y, z} : Finset (Fin D.m)) = {z, y} by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
      exact Finset.card_le_two
    omega
  have hyu_ne : y ≠ u := by
    intro h; subst h
    have hcard := fu.card; rw [hfu] at hcard
    have : ({z, y, y} : Finset (Fin D.m)).card ≤ 2 := by
      rw [show ({z, y, y} : Finset (Fin D.m)) = {z, y} by ext; simp]
      exact Finset.card_le_two
    omega
  have hyv_ne : y ≠ v := by
    intro h; subst h
    have hcard := fv.card; rw [hfv] at hcard
    have : ({z, y, y} : Finset (Fin D.m)).card ≤ 2 := by
      rw [show ({z, y, y} : Finset (Fin D.m)) = {z, y} by ext; simp]
      exact Finset.card_le_two
    omega
  have huv : u ≠ v := by
    intro h; subst h
    exact huv_ne (Subtype.ext (hfu.trans hfv.symm))
  have hy_mem : y ∈ neighbors D.center z := mem_neighbors.mpr hzy
  have hu_mem : u ∈ neighbors D.center z := mem_neighbors.mpr
    (adjacent_of_face D fu hzu_ne (by rw [hfu]; simp) (by rw [hfu]; simp))
  have hv_mem : v ∈ neighbors D.center z := mem_neighbors.mpr
    (adjacent_of_face D fv hzv_ne (by rw [hfv]; simp) (by rw [hfv]; simp))
  have hsub3 : ({y, u, v} : Finset (Fin D.m)) ⊆ neighbors D.center z := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({y, u, v} : Finset (Fin D.m)).card = 3 := by simp [hyu_ne, hyv_ne, huv]
  have hsdiff_card : (neighbors D.center z \ {y, u, v}).card = 1 := by
    have hadd := Finset.card_sdiff_add_card_eq_card hsub3
    omega
  obtain ⟨w, hw_sdiff⟩ := Finset.card_eq_one.mp hsdiff_card
  have hw_mem_sdiff : w ∈ neighbors D.center z \ {y, u, v} := by rw [hw_sdiff]; simp
  have hw_mem : w ∈ neighbors D.center z := (Finset.mem_sdiff.mp hw_mem_sdiff).1
  have hw_not : w ∉ ({y, u, v} : Finset (Fin D.m)) := (Finset.mem_sdiff.mp hw_mem_sdiff).2
  have hwy : w ≠ y := fun h => hw_not (by simp [h])
  have hwu : w ≠ u := fun h => hw_not (by simp [h])
  have hwv : w ≠ v := fun h => hw_not (by simp [h])
  have hwz : w ≠ z := (mem_neighbors.mp hw_mem).1.symm
  have hneigh_eq : neighbors D.center z = {y, u, v, w} := by
    ext x
    constructor
    · intro hx
      by_cases h3 : x ∈ ({y, u, v} : Finset (Fin D.m))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h3 ⊢; tauto
      · have : x ∈ neighbors D.center z \ {y, u, v} := Finset.mem_sdiff.mpr ⟨hx, h3⟩
        rw [hw_sdiff, Finset.mem_singleton] at this
        simp [this]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hinc_card : Fintype.card (IncidentFace D.center z) = 4 := by
    rw [incident_card_eq_neighbor_card D.normalizedCover ((mem_interiorSites_iff D z).mp hz), hdeg]
  obtain ⟨gu, hgu_ne, hgu_z, hgu_u⟩ :=
    interior_edge_second_face_of_mem D hz fu (by rw [hfu]; simp) (by rw [hfu]; simp) hzu_ne
  obtain ⟨a, ha_gu, haz, hau⟩ := face_exists_third_label gu z u
  have hgu_val : gu.val = {z, u, a} :=
    face_vertices_of_three D.normalizedCover gu hzu_ne haz.symm hau.symm hgu_z hgu_u ha_gu
  have hinc_w_card : (Finset.univ.filter (fun f : D.Face => z ∈ f.val ∧ w ∈ f.val)).card = 2 :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card
      D.normalizedCover ((mem_interiorSites_iff D z).mp hz) (mem_neighbors.mp hw_mem)
  obtain ⟨fw1, fw2, hfw_ne, hfw_eq⟩ := Finset.card_eq_two.mp hinc_w_card
  have hfw1_mem : fw1 ∈ Finset.univ.filter (fun f : D.Face => z ∈ f.val ∧ w ∈ f.val) := by
    rw [hfw_eq]; simp
  have hfw2_mem : fw2 ∈ Finset.univ.filter (fun f : D.Face => z ∈ f.val ∧ w ∈ f.val) := by
    rw [hfw_eq]; simp
  have hfw1_z : z ∈ fw1.val := (Finset.mem_filter.mp hfw1_mem).2.1
  have hfw1_w : w ∈ fw1.val := (Finset.mem_filter.mp hfw1_mem).2.2
  have hfw2_z : z ∈ fw2.val := (Finset.mem_filter.mp hfw2_mem).2.1
  have hfw2_w : w ∈ fw2.val := (Finset.mem_filter.mp hfw2_mem).2.2
  have hw_not_fu : w ∉ fu.val := by rw [hfu]; simp [hwz, hwy, hwu]
  have hw_not_fv : w ∉ fv.val := by rw [hfv]; simp [hwz, hwy, hwv]
  have hfw1_ne_fu : fw1 ≠ fu := fun h => hw_not_fu (h ▸ hfw1_w)
  have hfw1_ne_fv : fw1 ≠ fv := fun h => hw_not_fv (h ▸ hfw1_w)
  have hfw2_ne_fu : fw2 ≠ fu := fun h => hw_not_fu (h ▸ hfw2_w)
  have hfw2_ne_fv : fw2 ≠ fv := fun h => hw_not_fv (h ▸ hfw2_w)
  let F4 : Finset (IncidentFace D.center z) :=
    {⟨fu, by rw [hfu]; simp⟩, ⟨fv, by rw [hfv]; simp⟩, ⟨fw1, hfw1_z⟩, ⟨fw2, hfw2_z⟩}
  have hF4_card : F4.card = 4 := by
    simp [F4, huv_ne, hfw1_ne_fu.symm, hfw2_ne_fu.symm, hfw1_ne_fv.symm, hfw2_ne_fv.symm, hfw_ne]
  have hF4_univ : F4 = Finset.univ :=
    Finset.eq_univ_of_card F4 (hF4_card.trans hinc_card.symm)
  have hall (f : D.Face) (hf : z ∈ f.val) : f = fu ∨ f = fv ∨ f = fw1 ∨ f = fw2 := by
    have hmem : (⟨f, hf⟩ : IncidentFace D.center z) ∈ F4 := by rw [hF4_univ]; simp
    simp only [F4, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] at hmem
    exact hmem
  have hu_not_fv : u ∉ fv.val := by rw [hfv]; simp [hzu_ne.symm, hyu_ne.symm, huv]
  have hgu_ne_fv : gu ≠ fv := fun h => hu_not_fv (h ▸ hgu_u)
  have hgu_w : gu = fw1 ∨ gu = fw2 := by
    rcases hall gu hgu_z with rfl | rfl | h | h
    · exact (hgu_ne rfl).elim
    · exact (hgu_ne_fv rfl).elim
    · exact Or.inl h
    · exact Or.inr h
  have ha_eq_w : a = w := by
    have hw_gu : w ∈ gu.val := by rcases hgu_w with rfl | rfl <;> assumption
    rw [hgu_val] at hw_gu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_gu
    rcases hw_gu with h | h | h
    · exact (hwz h).elim
    · exact (hwu h).elim
    · exact h.symm
  obtain ⟨gv, hgv_ne, hgv_z, hgv_v⟩ :=
    interior_edge_second_face_of_mem D hz fv (by rw [hfv]; simp) (by rw [hfv]; simp) hzv_ne
  obtain ⟨b, hb_gv, hbz, hbv⟩ := face_exists_third_label gv z v
  have hgv_val : gv.val = {z, v, b} :=
    face_vertices_of_three D.normalizedCover gv hzv_ne hbz.symm hbv.symm hgv_z hgv_v hb_gv
  have hv_not_fu : v ∉ fu.val := by rw [hfu]; simp [hzv_ne.symm, hyv_ne.symm, huv.symm]
  have hgv_ne_fu : gv ≠ fu := fun h => hv_not_fu (h ▸ hgv_v)
  have hgv_w : gv = fw1 ∨ gv = fw2 := by
    rcases hall gv hgv_z with rfl | rfl | h | h
    · exact (hgv_ne_fu rfl).elim
    · exact (hgv_ne rfl).elim
    · exact Or.inl h
    · exact Or.inr h
  have hb_eq_w : b = w := by
    have hw_gv : w ∈ gv.val := by rcases hgv_w with rfl | rfl <;> assumption
    rw [hgv_val] at hw_gv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_gv
    rcases hw_gv with h | h | h
    · exact (hwz h).elim
    · exact (hwv h).elim
    · exact h.symm
  have hgu_ne_gv : gu ≠ gv := by
    intro h
    have hv_gu : v ∈ gu.val := h ▸ hgv_v
    rw [hgu_val, ha_eq_w] at hv_gu
    simp [hzv_ne.symm, huv.symm, hwv.symm] at hv_gu
  refine ⟨w, gu, gv, hwz, hwy, hwu, hwv, ha_eq_w ▸ hgu_val, hb_eq_w ▸ hgv_val, hneigh_eq, ?_⟩
  intro f hf
  rcases hall f hf with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · rcases hgu_w with h1 | h1 <;> rcases hgv_w with h2 | h2
    · exact (hgu_ne_gv (h1.trans h2.symm)).elim
    · exact Or.inr (Or.inr (Or.inl h1.symm))
    · exact Or.inr (Or.inr (Or.inr h2.symm))
    · exact (hgu_ne_gv (h1.trans h2.symm)).elim
  · rcases hgu_w with h1 | h1 <;> rcases hgv_w with h2 | h2
    · exact (hgu_ne_gv (h1.trans h2.symm)).elim
    · exact Or.inr (Or.inr (Or.inr h2.symm))
    · exact Or.inr (Or.inr (Or.inl h1.symm))
    · exact (hgu_ne_gv (h1.trans h2.symm)).elim

private theorem face_ne_of_not_mem {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {f g : D.Face} {x : Fin D.m} (hf : x ∈ f.val) (hg : x ∉ g.val) : f ≠ g :=
  fun h => hg (h ▸ hf)

private theorem no_closed_face_subfamily {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (S : Finset D.Face) (hne : S.Nonempty)
    (hclosed : ∀ f ∈ S, ∀ a b : Fin D.m, a ≠ b → a ∈ f.val → b ∈ f.val →
      ∃ g ∈ S, g ≠ f ∧ a ∈ g.val ∧ b ∈ g.val) : False := by
  obtain ⟨a, b, hab, hcard⟩ := actual_faces_have_free_edge D.distinct
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three S hne
  obtain ⟨f, hf_eq⟩ := Finset.card_eq_one.mp hcard
  have hf_mem : f ∈ S.filter (fun g => a ∈ g.val ∧ b ∈ g.val) := by rw [hf_eq]; simp
  obtain ⟨hfS, hfa, hfb⟩ := Finset.mem_filter.mp hf_mem
  obtain ⟨g, hgS, hgf, hga, hgb⟩ := hclosed f hfS a b hab hfa hfb
  have hg_mem : g ∈ S.filter (fun h => a ∈ h.val ∧ b ∈ h.val) :=
    Finset.mem_filter.mpr ⟨hgS, hga, hgb⟩
  rw [hf_eq, Finset.mem_singleton] at hg_mem
  exact hgf hg_mem

private theorem face_closed_of_three_partners {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {S : Finset D.Face} {f : D.Face} {x y z : Fin D.m}
    (hf : f.val = {x, y, z})
    (hxy : ∃ g ∈ S, g ≠ f ∧ x ∈ g.val ∧ y ∈ g.val)
    (hyz : ∃ g ∈ S, g ≠ f ∧ y ∈ g.val ∧ z ∈ g.val)
    (hzx : ∃ g ∈ S, g ≠ f ∧ z ∈ g.val ∧ x ∈ g.val) :
    ∀ a b : Fin D.m, a ≠ b → a ∈ f.val → b ∈ f.val →
      ∃ g ∈ S, g ≠ f ∧ a ∈ g.val ∧ b ∈ g.val := by
  intro a b hab ha hb
  rw [hf] at ha hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases hxy with ⟨gxy, h1, h2, h3, h4⟩
  rcases hyz with ⟨gyz, i1, i2, i3, i4⟩
  rcases hzx with ⟨gzx, j1, j2, j3, j4⟩
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact (hab rfl).elim
  · exact ⟨gxy, h1, h2, h3, h4⟩
  · exact ⟨gzx, j1, j2, j4, j3⟩
  · exact ⟨gxy, h1, h2, h4, h3⟩
  · exact (hab rfl).elim
  · exact ⟨gyz, i1, i2, i3, i4⟩
  · exact ⟨gzx, j1, j2, j3, j4⟩
  · exact ⟨gyz, i1, i2, i4, i3⟩
  · exact (hab rfl).elim

/-- A 6-face closed triangular bipyramid cannot occur in `D.faces`. -/
private theorem no_six_face_bipyramid {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {d₁ d₂ u v w : Fin D.m}
    (hd₁₂ : d₁ ≠ d₂) (hud₁ : u ≠ d₁) (hud₂ : u ≠ d₂) (hvd₁ : v ≠ d₁) (hvd₂ : v ≠ d₂)
    (huv : u ≠ v) (hwd₁ : w ≠ d₁) (hwd₂ : w ≠ d₂) (hwu : w ≠ u)
    {fu fv g₁u g₁v g₂u g₂v : D.Face}
    (hfu : fu.val = {d₁, d₂, u}) (hfv : fv.val = {d₁, d₂, v})
    (hg₁u : g₁u.val = {d₁, u, w}) (hg₁v : g₁v.val = {d₁, v, w})
    (hg₂u : g₂u.val = {d₂, u, w}) (hg₂v : g₂v.val = {d₂, v, w}) : False := by
  let S : Finset D.Face := {fu, fv, g₁u, g₁v, g₂u, g₂v}
  have n_fufv : fu ≠ fv := face_ne_of_not_mem (x := u) (by rw [hfu]; simp) (by rw [hfv]; simp [hud₁, hud₂, huv])
  have n_fug₁u : fu ≠ g₁u := face_ne_of_not_mem (x := d₂) (by rw [hfu]; simp) (by rw [hg₁u]; simp [hd₁₂.symm, hud₂.symm, hwd₂.symm])
  have n_fug₂u : fu ≠ g₂u := face_ne_of_not_mem (x := d₁) (by rw [hfu]; simp) (by rw [hg₂u]; simp [hd₁₂, hud₁.symm, hwd₁.symm])
  have n_fvg₁v : fv ≠ g₁v := face_ne_of_not_mem (x := d₂) (by rw [hfv]; simp) (by rw [hg₁v]; simp [hd₁₂.symm, hvd₂.symm, hwd₂.symm])
  have n_fvg₂v : fv ≠ g₂v := face_ne_of_not_mem (x := d₁) (by rw [hfv]; simp) (by rw [hg₂v]; simp [hd₁₂, hvd₁.symm, hwd₁.symm])
  have n_g₁ug₁v : g₁u ≠ g₁v := face_ne_of_not_mem (x := u) (by rw [hg₁u]; simp) (by rw [hg₁v]; simp [hud₁, huv, hwu.symm])
  have n_g₁ug₂u : g₁u ≠ g₂u := face_ne_of_not_mem (x := d₁) (by rw [hg₁u]; simp) (by rw [hg₂u]; simp [hd₁₂, hud₁.symm, hwd₁.symm])
  have n_g₁vg₂v : g₁v ≠ g₂v := face_ne_of_not_mem (x := d₁) (by rw [hg₁v]; simp) (by rw [hg₂v]; simp [hd₁₂, hvd₁.symm, hwd₁.symm])
  have n_g₂ug₂v : g₂u ≠ g₂v := face_ne_of_not_mem (x := u) (by rw [hg₂u]; simp) (by rw [hg₂v]; simp [hud₂, huv, hwu.symm])
  apply no_closed_face_subfamily D S ⟨fu, by simp [S]⟩
  intro f hf
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact face_closed_of_three_partners hfu
      ⟨fv, by simp [S], n_fufv.symm, by rw [hfv]; simp, by rw [hfv]; simp⟩
      ⟨g₂u, by simp [S], n_fug₂u.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      ⟨g₁u, by simp [S], n_fug₁u.symm, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
  · exact face_closed_of_three_partners hfv
      ⟨fu, by simp [S], n_fufv, by rw [hfu]; simp, by rw [hfu]; simp⟩
      ⟨g₂v, by simp [S], n_fvg₂v.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      ⟨g₁v, by simp [S], n_fvg₁v.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
  · exact face_closed_of_three_partners hg₁u
      ⟨fu, by simp [S], n_fug₁u, by rw [hfu]; simp, by rw [hfu]; simp⟩
      ⟨g₂u, by simp [S], n_g₁ug₂u.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      ⟨g₁v, by simp [S], n_g₁ug₁v.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
  · exact face_closed_of_three_partners hg₁v
      ⟨fv, by simp [S], n_fvg₁v, by rw [hfv]; simp, by rw [hfv]; simp⟩
      ⟨g₂v, by simp [S], n_g₁vg₂v.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      ⟨g₁u, by simp [S], n_g₁ug₁v, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
  · exact face_closed_of_three_partners hg₂u
      ⟨fu, by simp [S], n_fug₂u, by rw [hfu]; simp, by rw [hfu]; simp⟩
      ⟨g₁u, by simp [S], n_g₁ug₂u, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      ⟨g₂v, by simp [S], n_g₂ug₂v.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
  · exact face_closed_of_three_partners hg₂v
      ⟨fv, by simp [S], n_fvg₂v, by rw [hfv]; simp, by rw [hfv]; simp⟩
      ⟨g₁v, by simp [S], n_g₁vg₂v, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      ⟨g₂u, by simp [S], n_g₂ug₂v, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩

/-- An 8-face closed triangulated octahedron cannot occur in `D.faces`. -/
private theorem no_eight_face_octahedron {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {d₁ d₂ u v w₁ w₂ : Fin D.m}
    (hd₁₂ : d₁ ≠ d₂) (hud₁ : u ≠ d₁) (hud₂ : u ≠ d₂) (hvd₁ : v ≠ d₁) (hvd₂ : v ≠ d₂)
    (huv : u ≠ v) (hw₁d₁ : w₁ ≠ d₁) (hw₁d₂ : w₁ ≠ d₂) (hw₁u : w₁ ≠ u)
    (hw₂d₁ : w₂ ≠ d₁) (hw₂d₂ : w₂ ≠ d₂) (hw₂u : w₂ ≠ u)
    {fu fv g₁u g₁v g₂u g₂v fuw fvw : D.Face}
    (hfu : fu.val = {d₁, d₂, u}) (hfv : fv.val = {d₁, d₂, v})
    (hg₁u : g₁u.val = {d₁, u, w₁}) (hg₁v : g₁v.val = {d₁, v, w₁})
    (hg₂u : g₂u.val = {d₂, u, w₂}) (hg₂v : g₂v.val = {d₂, v, w₂})
    (hfuw : fuw.val = {u, w₁, w₂}) (hfvw : fvw.val = {v, w₁, w₂}) : False := by
  let S : Finset D.Face := {fu, fv, g₁u, g₁v, g₂u, g₂v, fuw, fvw}
  have n_fufv : fu ≠ fv := face_ne_of_not_mem (x := u) (by rw [hfu]; simp) (by rw [hfv]; simp [hud₁, hud₂, huv])
  have n_fug₁u : fu ≠ g₁u := face_ne_of_not_mem (x := d₂) (by rw [hfu]; simp) (by rw [hg₁u]; simp [hd₁₂.symm, hud₂.symm, hw₁d₂.symm])
  have n_fug₂u : fu ≠ g₂u := face_ne_of_not_mem (x := d₁) (by rw [hfu]; simp) (by rw [hg₂u]; simp [hd₁₂, hud₁.symm, hw₂d₁.symm])
  have n_fvg₁v : fv ≠ g₁v := face_ne_of_not_mem (x := d₂) (by rw [hfv]; simp) (by rw [hg₁v]; simp [hd₁₂.symm, hvd₂.symm, hw₁d₂.symm])
  have n_fvg₂v : fv ≠ g₂v := face_ne_of_not_mem (x := d₁) (by rw [hfv]; simp) (by rw [hg₂v]; simp [hd₁₂, hvd₁.symm, hw₂d₁.symm])
  have n_g₁ug₁v : g₁u ≠ g₁v := face_ne_of_not_mem (x := u) (by rw [hg₁u]; simp) (by rw [hg₁v]; simp [hud₁, huv, hw₁u.symm])
  have n_g₂ug₂v : g₂u ≠ g₂v := face_ne_of_not_mem (x := u) (by rw [hg₂u]; simp) (by rw [hg₂v]; simp [hud₂, huv, hw₂u.symm])
  have n_g₁ufuw : g₁u ≠ fuw := face_ne_of_not_mem (x := d₁) (by rw [hg₁u]; simp) (by rw [hfuw]; simp [hud₁.symm, hw₁d₁.symm, hw₂d₁.symm])
  have n_g₁vfvw : g₁v ≠ fvw := face_ne_of_not_mem (x := d₁) (by rw [hg₁v]; simp) (by rw [hfvw]; simp [hvd₁.symm, hw₁d₁.symm, hw₂d₁.symm])
  have n_g₂ufuw : g₂u ≠ fuw := face_ne_of_not_mem (x := d₂) (by rw [hg₂u]; simp) (by rw [hfuw]; simp [hud₂.symm, hw₁d₂.symm, hw₂d₂.symm])
  have n_g₂vfvw : g₂v ≠ fvw := face_ne_of_not_mem (x := d₂) (by rw [hg₂v]; simp) (by rw [hfvw]; simp [hvd₂.symm, hw₁d₂.symm, hw₂d₂.symm])
  have n_fuwfvw : fuw ≠ fvw := face_ne_of_not_mem (x := u) (by rw [hfuw]; simp) (by rw [hfvw]; simp [huv, hw₁u.symm, hw₂u.symm])
  apply no_closed_face_subfamily D S ⟨fu, by simp [S]⟩
  intro f hf
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact face_closed_of_three_partners hfu
      ⟨fv, by simp [S], n_fufv.symm, by rw [hfv]; simp, by rw [hfv]; simp⟩
      ⟨g₂u, by simp [S], n_fug₂u.symm, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
      ⟨g₁u, by simp [S], n_fug₁u.symm, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
  · exact face_closed_of_three_partners hfv
      ⟨fu, by simp [S], n_fufv, by rw [hfu]; simp, by rw [hfu]; simp⟩
      ⟨g₂v, by simp [S], n_fvg₂v.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
      ⟨g₁v, by simp [S], n_fvg₁v.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
  · exact face_closed_of_three_partners hg₁u
      ⟨fu, by simp [S], n_fug₁u, by rw [hfu]; simp, by rw [hfu]; simp⟩
      ⟨fuw, by simp [S], n_g₁ufuw.symm, by rw [hfuw]; simp, by rw [hfuw]; simp⟩
      ⟨g₁v, by simp [S], n_g₁ug₁v.symm, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
  · exact face_closed_of_three_partners hg₁v
      ⟨fv, by simp [S], n_fvg₁v, by rw [hfv]; simp, by rw [hfv]; simp⟩
      ⟨fvw, by simp [S], n_g₁vfvw.symm, by rw [hfvw]; simp, by rw [hfvw]; simp⟩
      ⟨g₁u, by simp [S], n_g₁ug₁v, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
  · exact face_closed_of_three_partners hg₂u
      ⟨fu, by simp [S], n_fug₂u, by rw [hfu]; simp, by rw [hfu]; simp⟩
      ⟨fuw, by simp [S], n_g₂ufuw.symm, by rw [hfuw]; simp, by rw [hfuw]; simp⟩
      ⟨g₂v, by simp [S], n_g₂ug₂v.symm, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩
  · exact face_closed_of_three_partners hg₂v
      ⟨fv, by simp [S], n_fvg₂v, by rw [hfv]; simp, by rw [hfv]; simp⟩
      ⟨fvw, by simp [S], n_g₂vfvw.symm, by rw [hfvw]; simp, by rw [hfvw]; simp⟩
      ⟨g₂u, by simp [S], n_g₂ug₂v, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
  · exact face_closed_of_three_partners hfuw
      ⟨g₁u, by simp [S], n_g₁ufuw, by rw [hg₁u]; simp, by rw [hg₁u]; simp⟩
      ⟨fvw, by simp [S], n_fuwfvw.symm, by rw [hfvw]; simp, by rw [hfvw]; simp⟩
      ⟨g₂u, by simp [S], n_g₂ufuw, by rw [hg₂u]; simp, by rw [hg₂u]; simp⟩
  · exact face_closed_of_three_partners hfvw
      ⟨g₁v, by simp [S], n_g₁vfvw, by rw [hg₁v]; simp, by rw [hg₁v]; simp⟩
      ⟨fuw, by simp [S], n_fuwfvw, by rw [hfuw]; simp, by rw [hfuw]; simp⟩
      ⟨g₂v, by simp [S], n_g₂vfvw, by rw [hg₂v]; simp, by rw [hg₂v]; simp⟩

private theorem balanced_vertex_two_edges {V : Type*} [DecidableEq V]
    {E : Finset (V × V)} {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : ((a, b) ∈ E ∧ (b, a) ∉ E) ∨ ((b, a) ∈ E ∧ (a, b) ∉ E))
    (h2 : ((b, c) ∈ E ∧ (c, b) ∉ E) ∨ ((c, b) ∈ E ∧ (b, c) ∉ E))
    (honly : ∀ e ∈ E, (e.1 = b ∨ e.2 = b) →
      e = (a, b) ∨ e = (b, a) ∨ e = (b, c) ∨ e = (c, b))
    (hflow : (∑ e ∈ E, ((if e.1 = b then (1 : ℝ) else 0) - if e.2 = b then 1 else 0)) = 0) :
    ((a, b) ∈ E → (b, c) ∈ E) ∧ ((b, a) ∈ E → (c, b) ∈ E) := by
  let fl : V × V → ℝ := fun e => (if e.1 = b then (1 : ℝ) else 0) - if e.2 = b then 1 else 0
  have hsum_two {e1 e2 : V × V} (he1 : e1 ∈ E) (he2 : e2 ∈ E) (hne : e1 ≠ e2)
      (hother : ∀ e ∈ E, e ≠ e1 → e ≠ e2 → fl e = 0) : fl e1 + fl e2 = 0 := by
    have hsub : ({e1, e2} : Finset (V × V)) ⊆ E := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    have hsplit := Finset.sum_subset hsub (fun e he hnot => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hother e he hnot.1 hnot.2)
    rw [Finset.sum_pair hne] at hsplit
    exact hsplit.trans hflow
  have hzero_of_ne {e : V × V} (h1' : e.1 ≠ b) (h2' : e.2 ≠ b) : fl e = 0 := by
    dsimp [fl]; rw [ite_eq_right h1', ite_eq_right h2']; ring
  constructor
  · intro habE
    rcases h1 with ⟨_, hbaN⟩ | ⟨_, habN⟩
    · rcases h2 with ⟨hbcE, _⟩ | ⟨hcbE, hbcN⟩
      · exact hbcE
      · exfalso
        have hne : (a, b) ≠ (c, b) := fun h => hac (congrArg Prod.fst h)
        have h2s := hsum_two habE hcbE hne (fun e he hne1 hne2 => by
          by_cases ht : e.1 = b ∨ e.2 = b
          · rcases honly e he ht with rfl | rfl | rfl | rfl
            · exact (hne1 rfl).elim
            · exact (hbaN he).elim
            · exact (hbcN he).elim
            · exact (hne2 rfl).elim
          · have hnt := not_or.mp ht; exact hzero_of_ne hnt.1 hnt.2)
        dsimp [fl] at h2s
        rw [ite_eq_right hab, ite_eq_left rfl, ite_eq_right hbc.symm] at h2s
        norm_num at h2s
    · exact (habN habE).elim
  · intro hbaE
    rcases h1 with ⟨_, hbaN⟩ | ⟨_, habN⟩
    · exact (hbaN hbaE).elim
    · rcases h2 with ⟨hbcE, hcbN⟩ | ⟨hcbE, _⟩
      · exfalso
        have hne : (b, a) ≠ (b, c) := fun h => hac (congrArg Prod.snd h)
        have h2s := hsum_two hbaE hbcE hne (fun e he hne1 hne2 => by
          by_cases ht : e.1 = b ∨ e.2 = b
          · rcases honly e he ht with rfl | rfl | rfl | rfl
            · exact (habN he).elim
            · exact (hne1 rfl).elim
            · exact (hne2 rfl).elim
            · exact (hcbN he).elim
          · have hnt := not_or.mp ht; exact hzero_of_ne hnt.1 hnt.2)
        dsimp [fl] at h2s
        rw [ite_eq_left rfl, ite_eq_right hab, ite_eq_right hbc.symm] at h2s
        norm_num at h2s
      · exact hcbE

private theorem balanced_four_cycle {V : Type*} [DecidableEq V]
    {E : Finset (V × V)} {u w₁ v w₂ : V}
    (huw₁ : u ≠ w₁) (hw₁v : w₁ ≠ v) (hvw₂ : v ≠ w₂) (hw₂u : w₂ ≠ u)
    (huv : u ≠ v) (hw₁₂ : w₁ ≠ w₂)
    (hsub : E ⊆ {(u, w₁), (w₁, u), (w₁, v), (v, w₁), (v, w₂), (w₂, v), (w₂, u), (u, w₂)})
    (h1 : ((u, w₁) ∈ E ∧ (w₁, u) ∉ E) ∨ ((w₁, u) ∈ E ∧ (u, w₁) ∉ E))
    (h2 : ((w₁, v) ∈ E ∧ (v, w₁) ∉ E) ∨ ((v, w₁) ∈ E ∧ (w₁, v) ∉ E))
    (h3 : ((v, w₂) ∈ E ∧ (w₂, v) ∉ E) ∨ ((w₂, v) ∈ E ∧ (v, w₂) ∉ E))
    (h4 : ((w₂, u) ∈ E ∧ (u, w₂) ∉ E) ∨ ((u, w₂) ∈ E ∧ (w₂, u) ∉ E))
    (hflow : ∀ z : V, (∑ e ∈ E, ((if e.1 = z then (1 : ℝ) else 0) - if e.2 = z then 1 else 0)) = 0) :
    E = {(u, w₁), (w₁, v), (v, w₂), (w₂, u)} ∨ E = {(w₁, u), (v, w₁), (w₂, v), (u, w₂)} := by
  have hw₁ := balanced_vertex_two_edges huw₁ hw₁v huv h1 h2 (fun e he ht => by
    have hm := hsub he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · rcases ht with h | h <;> first | exact (hw₁v h.symm).elim | exact (hw₁₂ h.symm).elim
    · rcases ht with h | h <;> first | exact (hw₁₂ h.symm).elim | exact (hw₁v h.symm).elim
    · rcases ht with h | h <;> first | exact (hw₁₂ h.symm).elim | exact (huw₁ h).elim
    · rcases ht with h | h <;> first | exact (huw₁ h).elim | exact (hw₁₂ h.symm).elim) (hflow w₁)
  have hv := balanced_vertex_two_edges hw₁v hvw₂ hw₁₂ h2 h3 (fun e he ht => by
    have hm := hsub he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases ht with h | h <;> first | exact (huv h).elim | exact (hw₁v h).elim
    · rcases ht with h | h <;> first | exact (hw₁v h).elim | exact (huv h).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · rcases ht with h | h <;> first | exact (hvw₂ h.symm).elim | exact (huv h).elim
    · rcases ht with h | h <;> first | exact (huv h).elim | exact (hvw₂ h.symm).elim) (hflow v)
  have hw₂ := balanced_vertex_two_edges hvw₂ hw₂u huv.symm h3 h4 (fun e he ht => by
    have hm := hsub he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases ht with h | h <;> first | exact (hw₂u h.symm).elim | exact (hw₁₂ h).elim
    · rcases ht with h | h <;> first | exact (hw₁₂ h).elim | exact (hw₂u h.symm).elim
    · rcases ht with h | h <;> first | exact (hw₁₂ h).elim | exact (hvw₂ h).elim
    · rcases ht with h | h <;> first | exact (hvw₂ h).elim | exact (hw₁₂ h).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))) (hflow w₂)
  rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
  · have h2a : (w₁, v) ∈ E := hw₁.1 h1a
    have h3a : (v, w₂) ∈ E := hv.1 h2a
    have h4a : (w₂, u) ∈ E := hw₂.1 h3a
    have h2b : (v, w₁) ∉ E := by rcases h2 with ⟨_, hb⟩ | ⟨_, ha⟩; exact hb; exact (ha h2a).elim
    have h3b : (w₂, v) ∉ E := by rcases h3 with ⟨_, hb⟩ | ⟨_, ha⟩; exact hb; exact (ha h3a).elim
    have h4b : (u, w₂) ∉ E := by rcases h4 with ⟨_, hb⟩ | ⟨_, ha⟩; exact hb; exact (ha h4a).elim
    left
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      have hm := hsub he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (h1b he).elim
      · exact Or.inr (Or.inl rfl)
      · exact (h2b he).elim
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact (h3b he).elim
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact (h4b he).elim
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  · have h2a : (v, w₁) ∈ E := hw₁.2 h1a
    have h3a : (w₂, v) ∈ E := hv.2 h2a
    have h4a : (u, w₂) ∈ E := hw₂.2 h3a
    have h2b : (w₁, v) ∉ E := by rcases h2 with ⟨_, hb⟩ | ⟨_, ha⟩; exact (hb h2a).elim; exact ha
    have h3b : (v, w₂) ∉ E := by rcases h3 with ⟨_, hb⟩ | ⟨_, ha⟩; exact (hb h3a).elim; exact ha
    have h4b : (w₂, u) ∉ E := by rcases h4 with ⟨_, hb⟩ | ⟨_, ha⟩; exact (hb h4a).elim; exact ha
    right
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      have hm := hsub he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (h1b he).elim
      · exact Or.inl rfl
      · exact (h2b he).elim
      · exact Or.inr (Or.inl rfl)
      · exact (h3b he).elim
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact (h4b he).elim
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl) <;> assumption

private theorem pair_not_in_boundary {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (S : Finset D.Face) {a b : Fin D.m} {f g : D.Face}
    (hf : f ∈ S) (hg : g ∈ S) (hfg : f ≠ g) (hab : a ≠ b)
    (hfa : a ∈ f.val) (hfb : b ∈ f.val) (hga : a ∈ g.val) (hgb : b ∈ g.val) :
    let bndE := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges S
      (fun t => directedEdges (positiveTriangle t))
    (a, b) ∉ bndE ∧ (b, a) ∉ bndE := by
  intro bndE
  let allE := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges S
    (fun t => directedEdges (positiveTriangle t))
  have h1 := (directed_or_swap_iff _ (positiveTriangle f) (positiveTriangle_valid D.normalizedCover f) a b).mpr
    ⟨hab, by rwa [positiveTriangle_vertices], by rwa [positiveTriangle_vertices]⟩
  have h2 := (directed_or_swap_iff _ (positiveTriangle g) (positiveTriangle_valid D.normalizedCover g) a b).mpr
    ⟨hab, by rwa [positiveTriangle_vertices], by rwa [positiveTriangle_vertices]⟩
  have hb : (a, b) ∈ allE ∧ (b, a) ∈ allE := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hfg (directed_edge_unique D.normalizedCover f g (a, b) h1 h2)).elim
    · exact ⟨Finset.mem_biUnion.mpr ⟨f, hf, h1⟩, Finset.mem_biUnion.mpr ⟨g, hg, h2⟩⟩
    · exact ⟨Finset.mem_biUnion.mpr ⟨g, hg, h2⟩, Finset.mem_biUnion.mpr ⟨f, hf, h1⟩⟩
    · exact (hfg (directed_edge_unique D.normalizedCover f g (b, a) h1 h2)).elim
  exact ⟨fun h => (Finset.mem_filter.mp h).2 hb.2, fun h => (Finset.mem_filter.mp h).2 hb.1⟩

private theorem pair_unique_in_boundary {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (S : Finset D.Face) {a b : Fin D.m} {f : D.Face}
    (hf : f ∈ S) (hab : a ≠ b) (hfa : a ∈ f.val) (hfb : b ∈ f.val)
    (honly : ∀ g ∈ S, a ∈ g.val → b ∈ g.val → g = f) :
    let bndE := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges S
      (fun t => directedEdges (positiveTriangle t))
    ((a, b) ∈ bndE ∧ (b, a) ∉ bndE) ∨ ((b, a) ∈ bndE ∧ (a, b) ∉ bndE) := by
  intro bndE
  let allE := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges S
    (fun t => directedEdges (positiveTriangle t))
  have hno_rev (g : D.Face) {x y : Fin D.m}
      (h1 : (x, y) ∈ directedEdges (positiveTriangle g))
      (h2 : (y, x) ∈ directedEdges (positiveTriangle g)) : False := by
    have ht := positiveTriangle_valid D.normalizedCover g
    have hxy := ht.1.ne
    have hyz := ht.2.1.ne
    have hzx := ht.2.2.ne
    simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact hxy h1'.symm
    · exact hzx h2'.symm
    · exact hyz h1'
    · exact hzx h1'
    · exact hyz h1'.symm
    · exact hxy h2'.symm
    · exact hyz h2'.symm
    · exact hxy h1'
    · exact hzx h1'.symm
  have h1 := (directed_or_swap_iff _ (positiveTriangle f) (positiveTriangle_valid D.normalizedCover f) a b).mpr
    ⟨hab, by rwa [positiveTriangle_vertices], by rwa [positiveTriangle_vertices]⟩
  rcases h1 with h1 | h1
  · left
    have hnotrev : (b, a) ∉ allE := by
      intro hrev
      obtain ⟨g, hg, hge⟩ := Finset.mem_biUnion.mp hrev
      have hm := (directed_or_swap_iff _ (positiveTriangle g) (positiveTriangle_valid D.normalizedCover g) a b).mp (Or.inr hge)
      rw [positiveTriangle_vertices] at hm
      have hgf : g = f := honly g hg hm.2.1 hm.2.2
      subst hgf
      exact hno_rev g h1 hge
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f, hf, h1⟩, hnotrev⟩,
      fun h => hnotrev (Finset.mem_filter.mp h).1⟩
  · right
    have hnotdir : (a, b) ∉ allE := by
      intro hdir
      obtain ⟨g, hg, hge⟩ := Finset.mem_biUnion.mp hdir
      have hm := (directed_or_swap_iff _ (positiveTriangle g) (positiveTriangle_valid D.normalizedCover g) a b).mp (Or.inl hge)
      rw [positiveTriangle_vertices] at hm
      have hgf : g = f := honly g hg hm.2.1 hm.2.2
      subst hgf
      exact hno_rev g hge h1
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f, hf, h1⟩, hnotdir⟩,
      fun h => hnotdir (Finset.mem_filter.mp h).1⟩

private theorem six_face_bnd_subset {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {d₁ d₂ u v w₁ w₂ : Fin D.m} {fu fv g₁u g₁v g₂u g₂v : D.Face}
    (hfu : fu.val = {d₁, d₂, u}) (hfv : fv.val = {d₁, d₂, v})
    (hg₁u : g₁u.val = {d₁, u, w₁}) (hg₁v : g₁v.val = {d₁, v, w₁})
    (hg₂u : g₂u.val = {d₂, u, w₂}) (hg₂v : g₂v.val = {d₂, v, w₂})
    (B : Finset (Fin D.m × Fin D.m))
    (hsrc : ∀ e ∈ B, ∃ f ∈ ({fu, fv, g₁u, g₁v, g₂u, g₂v} : Finset D.Face),
      e ∈ directedEdges (positiveTriangle f))
    (hnb_d₁d₂ : (d₁, d₂) ∉ B ∧ (d₂, d₁) ∉ B)
    (hnb_d₁u : (d₁, u) ∉ B ∧ (u, d₁) ∉ B)
    (hnb_d₂u : (d₂, u) ∉ B ∧ (u, d₂) ∉ B)
    (hnb_d₁v : (d₁, v) ∉ B ∧ (v, d₁) ∉ B)
    (hnb_d₂v : (d₂, v) ∉ B ∧ (v, d₂) ∉ B)
    (hnb_d₁w₁ : (d₁, w₁) ∉ B ∧ (w₁, d₁) ∉ B)
    (hnb_d₂w₂ : (d₂, w₂) ∉ B ∧ (w₂, d₂) ∉ B) :
    B ⊆ {(u, w₁), (w₁, u), (w₁, v), (v, w₁), (v, w₂), (w₂, v), (w₂, u), (u, w₂)} := by
  intro e he
  obtain ⟨f, hfS, hef⟩ := hsrc e he
  obtain ⟨_, _, ha, hb, hab, _, _, _⟩ := directed_edge_owners D.normalizedCover f hef
  rcases e with ⟨a, b⟩
  dsimp only at ha hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at hfS
  rcases hfS with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hfu] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact (hnb_d₁d₂.1 he).elim
    · exact (hnb_d₁u.1 he).elim
    · exact (hnb_d₁d₂.2 he).elim
    · exact (hab rfl).elim
    · exact (hnb_d₂u.1 he).elim
    · exact (hnb_d₁u.2 he).elim
    · exact (hnb_d₂u.2 he).elim
    · exact (hab rfl).elim
  · rw [hfv] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact (hnb_d₁d₂.1 he).elim
    · exact (hnb_d₁v.1 he).elim
    · exact (hnb_d₁d₂.2 he).elim
    · exact (hab rfl).elim
    · exact (hnb_d₂v.1 he).elim
    · exact (hnb_d₁v.2 he).elim
    · exact (hnb_d₂v.2 he).elim
    · exact (hab rfl).elim
  · rw [hg₁u] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact (hnb_d₁u.1 he).elim
    · exact (hnb_d₁w₁.1 he).elim
    · exact (hnb_d₁u.2 he).elim
    · exact (hab rfl).elim
    · simp only [Finset.mem_insert, true_or]
    · exact (hnb_d₁w₁.2 he).elim
    · simp only [Finset.mem_insert, true_or, or_true]
    · exact (hab rfl).elim
  · rw [hg₁v] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact (hnb_d₁v.1 he).elim
    · exact (hnb_d₁w₁.1 he).elim
    · exact (hnb_d₁v.2 he).elim
    · exact (hab rfl).elim
    · simp only [Finset.mem_insert, true_or, or_true]
    · exact (hnb_d₁w₁.2 he).elim
    · simp only [Finset.mem_insert, true_or, or_true]
    · exact (hab rfl).elim
  · rw [hg₂u] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact (hnb_d₂u.1 he).elim
    · exact (hnb_d₂w₂.1 he).elim
    · exact (hnb_d₂u.2 he).elim
    · exact (hab rfl).elim
    · simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
    · exact (hnb_d₂w₂.2 he).elim
    · simp only [Finset.mem_insert, true_or, or_true]
    · exact (hab rfl).elim
  · rw [hg₂v] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact (hnb_d₂v.1 he).elim
    · exact (hnb_d₂w₂.1 he).elim
    · exact (hnb_d₂v.2 he).elim
    · exact (hab rfl).elim
    · simp only [Finset.mem_insert, true_or, or_true]
    · exact (hnb_d₂w₂.2 he).elim
    · simp only [Finset.mem_insert, true_or, or_true]
    · exact (hab rfl).elim

/-- Area of the 6-face internal patch `{fu, fv, g₁u, g₁v, g₂u, g₂v}` bounded by
`1/4` of the sum of squared lengths of the 4 outer edges `uw₁, w₁v, vw₂, w₂u`. -/
private theorem six_face_patch_area_le {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {d₁ d₂ u v w₁ w₂ : Fin D.m}
    (hd₁₂ : d₁ ≠ d₂) (hud₁ : u ≠ d₁) (hud₂ : u ≠ d₂) (hvd₁ : v ≠ d₁) (hvd₂ : v ≠ d₂)
    (huv : u ≠ v) (hw₁d₁ : w₁ ≠ d₁) (hw₁d₂ : w₁ ≠ d₂) (hw₁u : w₁ ≠ u) (hw₁v : w₁ ≠ v)
    (hw₂d₁ : w₂ ≠ d₁) (hw₂d₂ : w₂ ≠ d₂) (hw₂u : w₂ ≠ u) (hw₂v : w₂ ≠ v) (hw₁₂ : w₁ ≠ w₂)
    {fu fv g₁u g₁v g₂u g₂v : D.Face}
    (hfu : fu.val = {d₁, d₂, u}) (hfv : fv.val = {d₁, d₂, v})
    (hg₁u : g₁u.val = {d₁, u, w₁}) (hg₁v : g₁v.val = {d₁, v, w₁})
    (hg₂u : g₂u.val = {d₂, u, w₂}) (hg₂v : g₂v.val = {d₂, v, w₂}) :
    (∑ f ∈ ({fu, fv, g₁u, g₁v, g₂u, g₂v} : Finset D.Face), VoronoiStarArea.area f) ≤
      (sqDist (D.center u) (D.center w₁) + sqDist (D.center w₁) (D.center v) +
        sqDist (D.center v) (D.center w₂) + sqDist (D.center w₂) (D.center u)) / 4 := by
  let S₆ : Finset D.Face := {fu, fv, g₁u, g₁v, g₂u, g₂v}
  let wt : Fin D.m × Fin D.m → ℝ := fun e => cross (D.center e.1) (D.center e.2)
  let bndE := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges S₆
    (fun f => directedEdges (positiveTriangle f))
  have hS₆_sum := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary
    S₆ (fun f => directedEdges (positiveTriangle f)) wt
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by dsimp [wt, cross]; ring)
  have hmemS_fu : fu ∈ S₆ := by simp only [S₆, Finset.mem_insert, true_or]
  have hmemS_fv : fv ∈ S₆ := by simp only [S₆, Finset.mem_insert, true_or, or_true]
  have hmemS_g₁u : g₁u ∈ S₆ := by simp only [S₆, Finset.mem_insert, true_or, or_true]
  have hmemS_g₁v : g₁v ∈ S₆ := by simp only [S₆, Finset.mem_insert, true_or, or_true]
  have hmemS_g₂u : g₂u ∈ S₆ := by simp only [S₆, Finset.mem_insert, true_or, or_true]
  have hmemS_g₂v : g₂v ∈ S₆ := by simp only [S₆, Finset.mem_insert, Finset.mem_singleton, or_true]
  have m3_1 {a b c : Fin D.m} : a ∈ ({a, b, c} : Finset (Fin D.m)) := by
    simp only [Finset.mem_insert, true_or]
  have m3_2 {a b c : Fin D.m} : b ∈ ({a, b, c} : Finset (Fin D.m)) := by
    simp only [Finset.mem_insert, true_or, or_true]
  have m3_3 {a b c : Fin D.m} : c ∈ ({a, b, c} : Finset (Fin D.m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have nm3 {x a b c : Fin D.m} (h1 : x ≠ a) (h2 : x ≠ b) (h3 : x ≠ c) :
      x ∉ ({a, b, c} : Finset (Fin D.m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2, h3, or_self, not_false_eq_true]
  have n_fufv : fu ≠ fv := face_ne_of_not_mem (x := u) (hfu ▸ m3_3) (hfv ▸ nm3 hud₁ hud₂ huv)
  have n_fug₁u : fu ≠ g₁u := face_ne_of_not_mem (x := d₂) (hfu ▸ m3_2) (hg₁u ▸ nm3 hd₁₂.symm hud₂.symm hw₁d₂.symm)
  have n_fug₂u : fu ≠ g₂u := face_ne_of_not_mem (x := d₁) (hfu ▸ m3_1) (hg₂u ▸ nm3 hd₁₂ hud₁.symm hw₂d₁.symm)
  have n_fvg₁v : fv ≠ g₁v := face_ne_of_not_mem (x := d₂) (hfv ▸ m3_2) (hg₁v ▸ nm3 hd₁₂.symm hvd₂.symm hw₁d₂.symm)
  have n_fvg₂v : fv ≠ g₂v := face_ne_of_not_mem (x := d₁) (hfv ▸ m3_1) (hg₂v ▸ nm3 hd₁₂ hvd₁.symm hw₂d₁.symm)
  have n_g₁ug₁v : g₁u ≠ g₁v := face_ne_of_not_mem (x := u) (hg₁u ▸ m3_2) (hg₁v ▸ nm3 hud₁ huv hw₁u.symm)
  have n_g₂ug₂v : g₂u ≠ g₂v := face_ne_of_not_mem (x := u) (hg₂u ▸ m3_2) (hg₂v ▸ nm3 hud₂ huv hw₂u.symm)
  have hnb_d₁d₂ := pair_not_in_boundary D S₆ hmemS_fu hmemS_fv n_fufv hd₁₂
    (hfu ▸ m3_1) (hfu ▸ m3_2) (hfv ▸ m3_1) (hfv ▸ m3_2)
  have hnb_d₁u := pair_not_in_boundary D S₆ hmemS_fu hmemS_g₁u n_fug₁u hud₁.symm
    (hfu ▸ m3_1) (hfu ▸ m3_3) (hg₁u ▸ m3_1) (hg₁u ▸ m3_2)
  have hnb_d₂u := pair_not_in_boundary D S₆ hmemS_fu hmemS_g₂u n_fug₂u hud₂.symm
    (hfu ▸ m3_2) (hfu ▸ m3_3) (hg₂u ▸ m3_1) (hg₂u ▸ m3_2)
  have hnb_d₁v := pair_not_in_boundary D S₆ hmemS_fv hmemS_g₁v n_fvg₁v hvd₁.symm
    (hfv ▸ m3_1) (hfv ▸ m3_3) (hg₁v ▸ m3_1) (hg₁v ▸ m3_2)
  have hnb_d₂v := pair_not_in_boundary D S₆ hmemS_fv hmemS_g₂v n_fvg₂v hvd₂.symm
    (hfv ▸ m3_2) (hfv ▸ m3_3) (hg₂v ▸ m3_1) (hg₂v ▸ m3_2)
  have hnb_d₁w₁ := pair_not_in_boundary D S₆ hmemS_g₁u hmemS_g₁v n_g₁ug₁v hw₁d₁.symm
    (hg₁u ▸ m3_1) (hg₁u ▸ m3_3) (hg₁v ▸ m3_1) (hg₁v ▸ m3_3)
  have hnb_d₂w₂ := pair_not_in_boundary D S₆ hmemS_g₂u hmemS_g₂v n_g₂ug₂v hw₂d₂.symm
    (hg₂u ▸ m3_1) (hg₂u ▸ m3_3) (hg₂v ▸ m3_1) (hg₂v ▸ m3_3)
  have hbnd_subset :
      bndE ⊆ {(u, w₁), (w₁, u), (w₁, v), (v, w₁), (v, w₂), (w₂, v), (w₂, u), (u, w₂)} :=
    six_face_bnd_subset D hfu hfv hg₁u hg₁v hg₂u hg₂v bndE
      (fun _ he => Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1)
      hnb_d₁d₂ hnb_d₁u hnb_d₂u hnb_d₁v hnb_d₂v hnb_d₁w₁ hnb_d₂w₂
  -- Each of the 4 outer edges occurs in a unique face of S₆.
  have hu1 := pair_unique_in_boundary D S₆ hmemS_g₁u hw₁u.symm (hg₁u ▸ m3_2) (hg₁u ▸ m3_3) (by
    intro g hg hgu hgw; simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (nm3 hw₁d₁ hw₁d₂ hw₁u (hfu ▸ hgw)).elim
    · exact (nm3 hw₁d₁ hw₁d₂ hw₁v (hfv ▸ hgw)).elim
    · rfl
    · exact (nm3 hud₁ huv hw₁u.symm (hg₁v ▸ hgu)).elim
    · exact (nm3 hw₁d₂ hw₁u hw₁₂ (hg₂u ▸ hgw)).elim
    · exact (nm3 hw₁d₂ hw₁v hw₁₂ (hg₂v ▸ hgw)).elim)
  have hu2 := pair_unique_in_boundary D S₆ hmemS_g₁v hw₁v (hg₁v ▸ m3_3) (hg₁v ▸ m3_2) (by
    intro g hg hgw hgv; simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (nm3 hw₁d₁ hw₁d₂ hw₁u (hfu ▸ hgw)).elim
    · exact (nm3 hw₁d₁ hw₁d₂ hw₁v (hfv ▸ hgw)).elim
    · exact (nm3 hvd₁ huv.symm hw₁v.symm (hg₁u ▸ hgv)).elim
    · rfl
    · exact (nm3 hw₁d₂ hw₁u hw₁₂ (hg₂u ▸ hgw)).elim
    · exact (nm3 hw₁d₂ hw₁v hw₁₂ (hg₂v ▸ hgw)).elim)
  have hu3 := pair_unique_in_boundary D S₆ hmemS_g₂v hw₂v.symm (hg₂v ▸ m3_2) (hg₂v ▸ m3_3) (by
    intro g hg hgv hgw; simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (nm3 hw₂d₁ hw₂d₂ hw₂u (hfu ▸ hgw)).elim
    · exact (nm3 hw₂d₁ hw₂d₂ hw₂v (hfv ▸ hgw)).elim
    · exact (nm3 hw₂d₁ hw₂u hw₁₂.symm (hg₁u ▸ hgw)).elim
    · exact (nm3 hw₂d₁ hw₂v hw₁₂.symm (hg₁v ▸ hgw)).elim
    · exact (nm3 hvd₂ huv.symm hw₂v.symm (hg₂u ▸ hgv)).elim
    · rfl)
  have hu4 := pair_unique_in_boundary D S₆ hmemS_g₂u hw₂u (hg₂u ▸ m3_3) (hg₂u ▸ m3_2) (by
    intro g hg hgw hgu; simp only [S₆, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (nm3 hw₂d₁ hw₂d₂ hw₂u (hfu ▸ hgw)).elim
    · exact (nm3 hw₂d₁ hw₂d₂ hw₂v (hfv ▸ hgw)).elim
    · exact (nm3 hw₂d₁ hw₂u hw₁₂.symm (hg₁u ▸ hgw)).elim
    · exact (nm3 hw₂d₁ hw₂v hw₁₂.symm (hg₁v ▸ hgw)).elim
    · rfl
    · exact (nm3 hud₂ huv hw₂u.symm (hg₂v ▸ hgu)).elim)
  have hflow_zero (z : Fin D.m) :
      (∑ e ∈ bndE, ((if e.1 = z then (1 : ℝ) else 0) - if e.2 = z then 1 else 0)) = 0 := by
    apply DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundary_sum_zero
      S₆ (fun f => directedEdges (positiveTriangle f))
      (fun e => (if e.1 = z then (1 : ℝ) else 0) - if e.2 = z then 1 else 0)
      (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
      (fun e _ => by dsimp [Prod.swap]; ring)
    intro f _
    let t := positiveTriangle f
    have ht := positiveTriangle_valid D.normalizedCover f
    have hAB : (t.a, t.b) ≠ (t.b, t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
    have hAC : (t.a, t.b) ≠ (t.c, t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
    have hBC : (t.b, t.c) ≠ (t.c, t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
    change (∑ e ∈ directedEdges t, ((if e.1 = z then (1 : ℝ) else 0) - if e.2 = z then 1 else 0)) = 0
    simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hAB, hAC, hBC, or_self, not_false_eq_true, Finset.sum_singleton]
    ring
  have hbnd_cycle : bndE = {(u, w₁), (w₁, v), (v, w₂), (w₂, u)} ∨
      bndE = {(w₁, u), (v, w₁), (w₂, v), (u, w₂)} :=
    balanced_four_cycle hw₁u.symm hw₁v hw₂v.symm hw₂u huv hw₁₂ hbnd_subset hu1 hu2 hu3 hu4 hflow_zero
  have hsum_eq : (∑ f ∈ S₆, VoronoiStarArea.area f) = (∑ e ∈ bndE, wt e) / 2 := by
    unfold VoronoiStarArea.area
    rw [← Finset.sum_div, hS₆_sum]
  rw [hsum_eq]
  have hq := quad_shoelace_le_quarter_sum (D.center u) (D.center w₁) (D.center v) (D.center w₂)
  rcases hbnd_cycle with hcy | hcy
  · rw [hcy]
    have hs : (∑ e ∈ ({(u, w₁), (w₁, v), (v, w₂), (w₂, u)} : Finset _), wt e) =
        cross (D.center u) (D.center w₁) + cross (D.center w₁) (D.center v) +
        cross (D.center v) (D.center w₂) + cross (D.center w₂) (D.center u) := by
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        hw₁u.symm, huv, hw₂u.symm, hw₁v, hw₁₂, hw₂v.symm, false_and, or_self,
        not_false_eq_true, Finset.sum_singleton, wt]
      ring
    rw [hs]
    have hle := le_abs_self (cross (D.center u) (D.center w₁) + cross (D.center w₁) (D.center v) +
      cross (D.center v) (D.center w₂) + cross (D.center w₂) (D.center u))
    linarith
  · rw [hcy]
    have hs : (∑ e ∈ ({(w₁, u), (v, w₁), (w₂, v), (u, w₂)} : Finset _), wt e) =
        -(cross (D.center u) (D.center w₁) + cross (D.center w₁) (D.center v) +
          cross (D.center v) (D.center w₂) + cross (D.center w₂) (D.center u)) := by
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        hw₁v, hw₁₂, hw₁u, hw₂v.symm, huv.symm, hw₂u, false_and, or_self,
        not_false_eq_true, Finset.sum_singleton, wt]
      dsimp [cross]; ring
    rw [hs]
    have hle := neg_le_abs (cross (D.center u) (D.center w₁) + cross (D.center w₁) (D.center v) +
      cross (D.center v) (D.center w₂) + cross (D.center w₂) (D.center u))
    linarith

/-- **Lemma 2B (geometric 10-face deficit bound)**: any adjacent pair of
degree-4 deep sites produces ten distinct Voronoi faces whose total area
deficit is at least `(10 A0 - 4 C1) D.rho² > (438838 / 10⁵) D.rho²`. -/
theorem lemma_2B_adjacent_deg4_deep_deficit {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hρ : 0 < D.rho)
    {d₁ d₂ : Fin D.m} (hd₁ : d₁ ∈ deepSites D.center) (hd₂ : d₂ ∈ deepSites D.center)
    (hadj : VoronoiAdjacent D.center d₁ d₂)
    (hdeg₁ : (neighbors D.center d₁).card = 4)
    (hdeg₂ : (neighbors D.center d₂).card = 4) :
    (10 * A0 - 4 * C1) * D.rho ^ 2 ≤
      ∑ f : D.Face, (A0 * D.rho ^ 2 - VoronoiStarArea.area f) := by
  have hd₁_int : d₁ ∈ D.interiorSites := by
    rw [interiorSites_eq D]; exact (Finset.mem_sdiff.mp hd₁).1
  have hd₂_int : d₂ ∈ D.interiorSites := by
    rw [interiorSites_eq D]; exact (Finset.mem_sdiff.mp hd₂).1
  have hd₁₂ : d₁ ≠ d₂ := hadj.1
  have hpair_card : (Finset.univ.filter (fun f : D.Face => d₁ ∈ f.val ∧ d₂ ∈ f.val)).card = 2 :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card
      D.normalizedCover ((mem_interiorSites_iff D d₁).mp hd₁_int) hadj
  obtain ⟨fu, fv, huv_face, hfuv_eq⟩ := Finset.card_eq_two.mp hpair_card
  have hfu_m : d₁ ∈ fu.val ∧ d₂ ∈ fu.val :=
    (Finset.mem_filter.mp (by rw [hfuv_eq]; simp : fu ∈ _)).2
  have hfv_m : d₁ ∈ fv.val ∧ d₂ ∈ fv.val :=
    (Finset.mem_filter.mp (by rw [hfuv_eq]; simp : fv ∈ _)).2
  obtain ⟨u, hu_fu, hud₁, hud₂⟩ := face_exists_third_label fu d₁ d₂
  obtain ⟨v, hv_fv, hvd₁, hvd₂⟩ := face_exists_third_label fv d₁ d₂
  have hfu_val : fu.val = {d₁, d₂, u} :=
    face_vertices_of_three D.normalizedCover fu hd₁₂ hud₁.symm hud₂.symm hfu_m.1 hfu_m.2 hu_fu
  have hfv_val : fv.val = {d₁, d₂, v} :=
    face_vertices_of_three D.normalizedCover fv hd₁₂ hvd₁.symm hvd₂.symm hfv_m.1 hfv_m.2 hv_fv
  have huv : u ≠ v := fun h => huv_face (Subtype.ext (hfu_val.trans (h ▸ hfv_val.symm)))
  obtain ⟨w₁, g₁u, g₁v, hw₁d₁, hw₁d₂, hw₁u, hw₁v, hg₁u, hg₁v, _, hall₁⟩ :=
    degree_four_star_structure D hd₁_int hadj hdeg₁ fu fv huv_face hfu_val hfv_val
  have hfu_val2 : fu.val = {d₂, d₁, u} := by rw [hfu_val]; ext x; simp; tauto
  have hfv_val2 : fv.val = {d₂, d₁, v} := by rw [hfv_val]; ext x; simp; tauto
  have hadj_symm : VoronoiAdjacent D.center d₂ d₁ :=
    ⟨hd₁₂.symm, hadj.2.choose, hadj.2.choose_spec.2, hadj.2.choose_spec.1⟩
  obtain ⟨w₂, g₂u, g₂v, hw₂d₂, hw₂d₁, hw₂u, hw₂v, hg₂u, hg₂v, _, _⟩ :=
    degree_four_star_structure D hd₂_int hadj_symm hdeg₂ fu fv huv_face hfu_val2 hfv_val2
  have hw₁₂ : w₁ ≠ w₂ := fun h =>
    no_six_face_bipyramid D hd₁₂ hud₁ hud₂ hvd₁ hvd₂ huv hw₁d₁ hw₁d₂ hw₁u
      hfu_val hfv_val hg₁u hg₁v (h ▸ hg₂u) (h ▸ hg₂v)
  have hu_int : u ∈ D.interiorSites := deep_neighbor_mem_interior D hd₁
    (adjacent_of_face D fu hud₁.symm (by rw [hfu_val]; simp) (by rw [hfu_val]; simp))
  have hv_int : v ∈ D.interiorSites := deep_neighbor_mem_interior D hd₁
    (adjacent_of_face D fv hvd₁.symm (by rw [hfv_val]; simp) (by rw [hfv_val]; simp))
  obtain ⟨h₁, hh₁_ne, hh₁_u, hh₁_w₁⟩ :=
    interior_edge_second_face_of_mem D hu_int g₁u (by rw [hg₁u]; simp) (by rw [hg₁u]; simp) hw₁u.symm
  obtain ⟨h₂, hh₂_ne, hh₂_v, hh₂_w₁⟩ :=
    interior_edge_second_face_of_mem D hv_int g₁v (by rw [hg₁v]; simp) (by rw [hg₁v]; simp) hw₁v.symm
  obtain ⟨h₃, hh₃_ne, hh₃_v, hh₃_w₂⟩ :=
    interior_edge_second_face_of_mem D hv_int g₂v (by rw [hg₂v]; simp) (by rw [hg₂v]; simp) hw₂v.symm
  obtain ⟨h₄, hh₄_ne, hh₄_u, hh₄_w₂⟩ :=
    interior_edge_second_face_of_mem D hu_int g₂u (by rw [hg₂u]; simp) (by rw [hg₂u]; simp) hw₂u.symm
  -- Pairwise distinctness of the 10 faces.
  have h6_1 : fu ≠ g₁u := face_ne_of_not_mem (x := d₂) (by rw [hfu_val]; simp) (by rw [hg₁u]; simp [hd₁₂.symm, hud₂.symm, hw₁d₂.symm])
  have h6_2 : fu ≠ g₁v := face_ne_of_not_mem (x := d₂) (by rw [hfu_val]; simp) (by rw [hg₁v]; simp [hd₁₂.symm, hvd₂.symm, hw₁d₂.symm])
  have h6_3 : fu ≠ g₂u := face_ne_of_not_mem (x := d₁) (by rw [hfu_val]; simp) (by rw [hg₂u]; simp [hd₁₂, hud₁.symm, hw₂d₁.symm])
  have h6_4 : fu ≠ g₂v := face_ne_of_not_mem (x := d₁) (by rw [hfu_val]; simp) (by rw [hg₂v]; simp [hd₁₂, hvd₁.symm, hw₂d₁.symm])
  have h6_5 : fv ≠ g₁u := face_ne_of_not_mem (x := d₂) (by rw [hfv_val]; simp) (by rw [hg₁u]; simp [hd₁₂.symm, hud₂.symm, hw₁d₂.symm])
  have h6_6 : fv ≠ g₁v := face_ne_of_not_mem (x := d₂) (by rw [hfv_val]; simp) (by rw [hg₁v]; simp [hd₁₂.symm, hvd₂.symm, hw₁d₂.symm])
  have h6_7 : fv ≠ g₂u := face_ne_of_not_mem (x := d₁) (by rw [hfv_val]; simp) (by rw [hg₂u]; simp [hd₁₂, hud₁.symm, hw₂d₁.symm])
  have h6_8 : fv ≠ g₂v := face_ne_of_not_mem (x := d₁) (by rw [hfv_val]; simp) (by rw [hg₂v]; simp [hd₁₂, hvd₁.symm, hw₂d₁.symm])
  have h6_9 : g₁u ≠ g₁v := face_ne_of_not_mem (x := u) (by rw [hg₁u]; simp) (by rw [hg₁v]; simp [hud₁, huv, hw₁u.symm])
  have h6_10 : g₁u ≠ g₂u := face_ne_of_not_mem (x := d₁) (by rw [hg₁u]; simp) (by rw [hg₂u]; simp [hd₁₂, hud₁.symm, hw₂d₁.symm])
  have h6_11 : g₁u ≠ g₂v := face_ne_of_not_mem (x := d₁) (by rw [hg₁u]; simp) (by rw [hg₂v]; simp [hd₁₂, hvd₁.symm, hw₂d₁.symm])
  have h6_12 : g₁v ≠ g₂u := face_ne_of_not_mem (x := d₁) (by rw [hg₁v]; simp) (by rw [hg₂u]; simp [hd₁₂, hud₁.symm, hw₂d₁.symm])
  have h6_13 : g₁v ≠ g₂v := face_ne_of_not_mem (x := d₁) (by rw [hg₁v]; simp) (by rw [hg₂v]; simp [hd₁₂, hvd₁.symm, hw₂d₁.symm])
  have h6_14 : g₂u ≠ g₂v := face_ne_of_not_mem (x := u) (by rw [hg₂u]; simp) (by rw [hg₂v]; simp [hud₂, huv, hw₂u.symm])
  have hh₁_6 : h₁ ≠ fu ∧ h₁ ≠ fv ∧ h₁ ≠ g₁u ∧ h₁ ≠ g₁v ∧ h₁ ≠ g₂u ∧ h₁ ≠ g₂v :=
    ⟨face_ne_of_not_mem hh₁_w₁ (by rw [hfu_val]; simp [hw₁d₁, hw₁d₂, hw₁u]),
     face_ne_of_not_mem hh₁_w₁ (by rw [hfv_val]; simp [hw₁d₁, hw₁d₂, hw₁v]),
     hh₁_ne,
     face_ne_of_not_mem hh₁_u (by rw [hg₁v]; simp [hud₁, huv, hw₁u.symm]),
     face_ne_of_not_mem hh₁_w₁ (by rw [hg₂u]; simp [hw₁d₂, hw₁u, hw₁₂]),
     face_ne_of_not_mem hh₁_w₁ (by rw [hg₂v]; simp [hw₁d₂, hw₁v, hw₁₂])⟩
  have hh₂_6 : h₂ ≠ fu ∧ h₂ ≠ fv ∧ h₂ ≠ g₁u ∧ h₂ ≠ g₁v ∧ h₂ ≠ g₂u ∧ h₂ ≠ g₂v :=
    ⟨face_ne_of_not_mem hh₂_w₁ (by rw [hfu_val]; simp [hw₁d₁, hw₁d₂, hw₁u]),
     face_ne_of_not_mem hh₂_w₁ (by rw [hfv_val]; simp [hw₁d₁, hw₁d₂, hw₁v]),
     face_ne_of_not_mem hh₂_v (by rw [hg₁u]; simp [hvd₁, huv.symm, hw₁v.symm]),
     hh₂_ne,
     face_ne_of_not_mem hh₂_w₁ (by rw [hg₂u]; simp [hw₁d₂, hw₁u, hw₁₂]),
     face_ne_of_not_mem hh₂_w₁ (by rw [hg₂v]; simp [hw₁d₂, hw₁v, hw₁₂])⟩
  have hh₃_6 : h₃ ≠ fu ∧ h₃ ≠ fv ∧ h₃ ≠ g₁u ∧ h₃ ≠ g₁v ∧ h₃ ≠ g₂u ∧ h₃ ≠ g₂v :=
    ⟨face_ne_of_not_mem hh₃_w₂ (by rw [hfu_val]; simp [hw₂d₁, hw₂d₂, hw₂u]),
     face_ne_of_not_mem hh₃_w₂ (by rw [hfv_val]; simp [hw₂d₁, hw₂d₂, hw₂v]),
     face_ne_of_not_mem hh₃_w₂ (by rw [hg₁u]; simp [hw₂d₁, hw₂u, hw₁₂.symm]),
     face_ne_of_not_mem hh₃_w₂ (by rw [hg₁v]; simp [hw₂d₁, hw₂v, hw₁₂.symm]),
     face_ne_of_not_mem hh₃_v (by rw [hg₂u]; simp [hvd₂, huv.symm, hw₂v.symm]),
     hh₃_ne⟩
  have hh₄_6 : h₄ ≠ fu ∧ h₄ ≠ fv ∧ h₄ ≠ g₁u ∧ h₄ ≠ g₁v ∧ h₄ ≠ g₂u ∧ h₄ ≠ g₂v :=
    ⟨face_ne_of_not_mem hh₄_w₂ (by rw [hfu_val]; simp [hw₂d₁, hw₂d₂, hw₂u]),
     face_ne_of_not_mem hh₄_w₂ (by rw [hfv_val]; simp [hw₂d₁, hw₂d₂, hw₂v]),
     face_ne_of_not_mem hh₄_w₂ (by rw [hg₁u]; simp [hw₂d₁, hw₂u, hw₁₂.symm]),
     face_ne_of_not_mem hh₄_w₂ (by rw [hg₁v]; simp [hw₂d₁, hw₂v, hw₁₂.symm]),
     hh₄_ne,
     face_ne_of_not_mem hh₄_u (by rw [hg₂v]; simp [hud₂, huv, hw₂u.symm])⟩
  have hh₁₃ : h₁ ≠ h₃ := by
    intro h
    have hsub : ({u, w₁, v, w₂} : Finset (Fin D.m)) ⊆ h₁.val := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hh₁_u
      · exact hh₁_w₁
      · exact h ▸ hh₃_v
      · exact h ▸ hh₃_w₂
    have h4 : ({u, w₁, v, w₂} : Finset (Fin D.m)).card = 4 := by
      simp [hw₁u.symm, huv, hw₂u.symm, hw₁v, hw₁₂, hw₂v.symm]
    have hle := Finset.card_le_card hsub
    rw [h4, h₁.card] at hle; omega
  have hh₂₄ : h₂ ≠ h₄ := by
    intro h
    have hsub : ({v, w₁, u, w₂} : Finset (Fin D.m)) ⊆ h₂.val := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hh₂_v
      · exact hh₂_w₁
      · exact h ▸ hh₄_u
      · exact h ▸ hh₄_w₂
    have h4 : ({v, w₁, u, w₂} : Finset (Fin D.m)).card = 4 := by
      simp [hw₁v.symm, huv.symm, hw₂v.symm, hw₁u, hw₁₂, hw₂u.symm]
    have hle := Finset.card_le_card hsub
    rw [h4, h₂.card] at hle; omega
  have hno_uv : ¬ VoronoiAdjacent D.center u v := by
    intro huv_adj
    obtain ⟨fuv, hfuv⟩ := three_cycle_is_face D
      (adjacent_of_face D fu hud₁.symm (by rw [hfu_val]; simp) (by rw [hfu_val]; simp))
      huv_adj
      (adjacent_of_face D fv hvd₁ (by rw [hfv_val]; simp) (by rw [hfv_val]; simp))
    rcases hall₁ fuv (by rw [hfuv]; simp) with rfl | rfl | rfl | rfl
    · have : d₂ ∈ ({d₁, u, v} : Finset (Fin D.m)) := by rw [← hfuv, hfu_val]; simp
      simp [hd₁₂.symm, hud₂.symm, hvd₂.symm] at this
    · have : d₂ ∈ ({d₁, u, v} : Finset (Fin D.m)) := by rw [← hfuv, hfv_val]; simp
      simp [hd₁₂.symm, hud₂.symm, hvd₂.symm] at this
    · have : w₁ ∈ ({d₁, u, v} : Finset (Fin D.m)) := by rw [← hfuv, hg₁u]; simp
      simp [hw₁d₁, hw₁u, hw₁v] at this
    · have : w₁ ∈ ({d₁, u, v} : Finset (Fin D.m)) := by rw [← hfuv, hg₁v]; simp
      simp [hw₁d₁, hw₁u, hw₁v] at this
  have hh₁₂ : h₁ ≠ h₂ := fun h => hno_uv (adjacent_of_face D h₁ huv hh₁_u (h ▸ hh₂_v))
  have hh₃₄ : h₃ ≠ h₄ := fun h => hno_uv (adjacent_of_face D h₃ huv (h ▸ hh₄_u) hh₃_v)
  have hno_w₁₂ : ¬ VoronoiAdjacent D.center w₁ w₂ := by
    intro hw_adj
    obtain ⟨fuw, hfuw⟩ := three_cycle_is_face D
      (adjacent_of_face D g₁u hw₁u.symm (by rw [hg₁u]; simp) (by rw [hg₁u]; simp))
      hw_adj
      (adjacent_of_face D g₂u hw₂u (by rw [hg₂u]; simp) (by rw [hg₂u]; simp))
    obtain ⟨fvw, hfvw⟩ := three_cycle_is_face D
      (adjacent_of_face D g₁v hw₁v.symm (by rw [hg₁v]; simp) (by rw [hg₁v]; simp))
      hw_adj
      (adjacent_of_face D g₂v hw₂v (by rw [hg₂v]; simp) (by rw [hg₂v]; simp))
    exact no_eight_face_octahedron D hd₁₂ hud₁ hud₂ hvd₁ hvd₂ huv hw₁d₁ hw₁d₂ hw₁u
      hw₂d₁ hw₂d₂ hw₂u hfu_val hfv_val hg₁u hg₁v hg₂u hg₂v hfuw hfvw
  have hh₂₃ : h₂ ≠ h₃ := fun h => hno_w₁₂ (adjacent_of_face D h₂ hw₁₂ hh₂_w₁ (h ▸ hh₃_w₂))
  have hh₁₄ : h₁ ≠ h₄ := fun h => hno_w₁₂ (adjacent_of_face D h₁ hw₁₂ hh₁_w₁ (h ▸ hh₄_w₂))
  -- Combine the 6-face internal area bound and the 4 single-edge external bounds.
  let S₆ : Finset D.Face := {fu, fv, g₁u, g₁v, g₂u, g₂v}
  have hS₆_area := six_face_patch_area_le D hd₁₂ hud₁ hud₂ hvd₁ hvd₂ huv hw₁d₁ hw₁d₂ hw₁u hw₁v
    hw₂d₁ hw₂d₂ hw₂u hw₂v hw₁₂ hfu_val hfv_val hg₁u hg₁v hg₂u hg₂v
  have ext_bound (h : D.Face) {a b : Fin D.m} (hab : a ≠ b) (ha : a ∈ h.val) (hb : b ∈ h.val) :
      sqDist (D.center a) (D.center b) / 4 + VoronoiStarArea.area h ≤ C1 * D.rho ^ 2 := by
    obtain ⟨c, hc, hca, hcb⟩ := face_exists_third_label h a b
    rw [face_area_eq_half_abs_orient D.normalizedCover h hab hca.symm hcb.symm ha hb hc]
    exact single_edge_external_face_bound hρ
      (D.witness_equal_distance h ha hb) (D.witness_equal_distance h hc ha)
      (D.witness_rods h ha)
  have he1 := ext_bound h₁ hw₁u.symm hh₁_u hh₁_w₁
  have he2 := ext_bound h₂ hw₁v hh₂_w₁ hh₂_v
  have he3 := ext_bound h₃ hw₂v.symm hh₃_v hh₃_w₂
  have he4 := ext_bound h₄ hw₂u hh₄_w₂ hh₄_u
  let S₁₀ : Finset D.Face := insert h₁ (insert h₂ (insert h₃ (insert h₄ S₆)))
  have hS₆_card : S₆.card = 6 := by
    simp [S₆, huv_face, h6_1, h6_2, h6_3, h6_4, h6_5, h6_6, h6_7, h6_8, h6_9, h6_10, h6_11,
      h6_12, h6_13, h6_14]
  have hh₄_not : h₄ ∉ S₆ := by
    simp [S₆, hh₄_6.1, hh₄_6.2.1, hh₄_6.2.2.1, hh₄_6.2.2.2.1, hh₄_6.2.2.2.2.1, hh₄_6.2.2.2.2.2]
  have hh₃_not : h₃ ∉ insert h₄ S₆ := by
    simp [S₆, hh₃₄, hh₃_6.1, hh₃_6.2.1, hh₃_6.2.2.1, hh₃_6.2.2.2.1, hh₃_6.2.2.2.2.1, hh₃_6.2.2.2.2.2]
  have hh₂_not : h₂ ∉ insert h₃ (insert h₄ S₆) := by
    simp [S₆, hh₂₃, hh₂₄, hh₂_6.1, hh₂_6.2.1, hh₂_6.2.2.1, hh₂_6.2.2.2.1, hh₂_6.2.2.2.2.1, hh₂_6.2.2.2.2.2]
  have hh₁_not : h₁ ∉ insert h₂ (insert h₃ (insert h₄ S₆)) := by
    simp [S₆, hh₁₂, hh₁₃, hh₁₄, hh₁_6.1, hh₁_6.2.1, hh₁_6.2.2.1, hh₁_6.2.2.2.1, hh₁_6.2.2.2.2.1, hh₁_6.2.2.2.2.2]
  have hS₁₀_card : S₁₀.card = 10 := by
    simp only [S₁₀, Finset.card_insert_of_notMem hh₁_not, Finset.card_insert_of_notMem hh₂_not,
      Finset.card_insert_of_notMem hh₃_not, Finset.card_insert_of_notMem hh₄_not, hS₆_card]
  have hS₁₀_area : (∑ f ∈ S₁₀, VoronoiStarArea.area f) =
      VoronoiStarArea.area h₁ + VoronoiStarArea.area h₂ +
        VoronoiStarArea.area h₃ + VoronoiStarArea.area h₄ +
        (∑ f ∈ S₆, VoronoiStarArea.area f) := by
    simp only [S₁₀, Finset.sum_insert hh₁_not, Finset.sum_insert hh₂_not,
      Finset.sum_insert hh₃_not, Finset.sum_insert hh₄_not]
    ring
  have hS₁₀_deficit : (10 * A0 - 4 * C1) * D.rho ^ 2 ≤
      ∑ f ∈ S₁₀, (A0 * D.rho ^ 2 - VoronoiStarArea.area f) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hS₁₀_card, nsmul_eq_mul, hS₁₀_area]
    push_cast
    linarith
  exact hS₁₀_deficit.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₁₀)
    (fun f _ _ => face_deficit_nonneg D.normalizedCover f))

/-- **Lemma 2B (exclusion corollary)**: if the global diagram area deficit is
bounded above by `D_upper * D.rho²` with `D_upper ≤ 438838 / 10⁵`, no two
degree-4 deep sites can be adjacent. -/
theorem lemma_2B_no_adjacent_deg4_deep {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hρ : 0 < D.rho) {D_upper : ℝ}
    (hcap : (∑ f : D.Face, (A0 * D.rho ^ 2 - VoronoiStarArea.area f)) ≤ D_upper * D.rho ^ 2)
    (hD : D_upper ≤ 438838 / 10 ^ 5)
    {d₁ d₂ : Fin D.m} (hd₁ : d₁ ∈ deepSites D.center) (hd₂ : d₂ ∈ deepSites D.center)
    (hadj : VoronoiAdjacent D.center d₁ d₂)
    (hdeg₁ : (neighbors D.center d₁).card = 4)
    (hdeg₂ : (neighbors D.center d₂).card = 4) : False := by
  have h1 := lemma_2B_adjacent_deg4_deep_deficit D hρ hd₁ hd₂ hadj hdeg₁ hdeg₂
  have h2 := lemma_2B_numeric_constant
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos hρ
  nlinarith

/-! ### Shifted Candidate Exit Wrapper -/

/-- Cyclic-shift alignment between the 16 candidate boundary sites and the
actual CCW boundary-owner cycle `D.boundary.owner`. -/
def ShiftedOwnerOrder {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (E : Site ≃ Fin D.m) (hB : D.B = 16) (s : Anchor) : Prop :=
  ∀ j : Anchor, E (boundarySite j) = D.boundary.owner (boundaryIndex D hB (j + s))

/-- Unwrapped cyclically shifted switch angle sequence preserving `cyclicGap`. -/
def shiftedSwitchAngle {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hB : D.B = 16) (s j : Anchor) : ℝ :=
  switchAngle D hB (j + s) + if j.val + s.val < 16 then 0 else 2 * Real.pi

theorem shiftedSwitchAngle_polar {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hB : D.B = 16) (s j : Anchor) :
    polar (shiftedSwitchAngle D hB s j) = D.boundary.switch (boundaryIndex D hB (j + s)) := by
  unfold shiftedSwitchAngle
  rw [← switch_turn D hB (j + s)]
  split_ifs
  · simp [polar]
  · simp [polar, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem shifted_cyclicGap {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hB : D.B = 16) (s j : Anchor) :
    cyclicGap (shiftedSwitchAngle D hB s) j = cyclicGap (switchAngle D hB) (j + s) := by
  unfold cyclicGap shiftedSwitchAngle
  have hadd : j + 1 + s = j + s + 1 := add_right_comm j 1 s
  rw [hadd]
  have hj_lt := j.isLt
  have hs_lt := s.isLt
  have hjs_val : (j + s).val = (j.val + s.val) % 16 := rfl
  have hj1_val : (j + 1).val = (j.val + 1) % 16 := rfl
  by_cases hj15 : j.val = 15
  · have hj1_0 : (j + 1).val = 0 := by rw [hj1_val, hj15]
    by_cases hs0 : s.val = 0
    · have h1 : j.val + s.val < 16 := by omega
      have h2 : (j + 1).val + s.val < 16 := by omega
      have h3 : (j + s).val = 15 := by rw [hjs_val, hj15, hs0]
      rw [ite_eq_left hj15, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]; ring
    · have h1 : ¬ (j.val + s.val < 16) := by omega
      have h2 : (j + 1).val + s.val < 16 := by omega
      have h3 : (j + s).val ≠ 15 := by rw [hjs_val]; omega
      rw [ite_eq_left hj15, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]; ring
  · have hj1_eq : (j + 1).val = j.val + 1 := by rw [hj1_val]; omega
    by_cases hsum : j.val + s.val < 15
    · have h1 : j.val + s.val < 16 := by omega
      have h2 : (j + 1).val + s.val < 16 := by omega
      have h3 : (j + s).val ≠ 15 := by rw [hjs_val]; omega
      rw [ite_eq_right hj15, ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]; ring
    · by_cases hsum15 : j.val + s.val = 15
      · have h1 : j.val + s.val < 16 := by omega
        have h2 : ¬ ((j + 1).val + s.val < 16) := by omega
        have h3 : (j + s).val = 15 := by rw [hjs_val, hsum15]
        rw [ite_eq_right hj15, ite_eq_left h1, ite_eq_right h2, ite_eq_left h3]; ring
      · have h1 : ¬ (j.val + s.val < 16) := by omega
        have h2 : ¬ ((j + 1).val + s.val < 16) := by omega
        have h3 : (j + s).val ≠ 15 := by rw [hjs_val]; omega
        rw [ite_eq_right hj15, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; ring

theorem shifted_measured_rim {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (E : Site ≃ Fin D.m) (hB : D.B = 16) (s : Anchor)
    (ho : ShiftedOwnerOrder D E hB s) :
    Rim (fun i => D.center (E i)) (shiftedSwitchAngle D hB s) D.rho := by
  intro j
  let k := boundaryIndex D hB (j + s)
  have h0 := (D.anchor_rods k).2
  have h1 := (D.anchor_rods (D.boundary.next k)).1
  rw [← D.boundary.switch_eq_next_start k] at h1
  have hadd : j + 1 + s = j + s + 1 := add_right_comm j 1 s
  dsimp only
  rw [shiftedSwitchAngle_polar, ho j, ho (j + 1), hadd, ← next_index D hB (j + s)]
  constructor
  · rw [sqDist_swap]; exact h0
  · rw [sqDist_swap]; exact h1

theorem shifted_boundary_match {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (E : Site ≃ Fin D.m) (hB : D.B = 16) (s : Anchor)
    (ho : ShiftedOwnerOrder D E hB s) (i : Fin 80) :
    physicalEdge D E i ∈
      Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary ↔
      ∃ j : Anchor, edgeSet i = rimSet j := by
  have he (j : Anchor) :
      Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge D.boundary
        (boundaryIndex D hB (j + s)) = (rimSet j).map E.toEmbedding := by
    have hadd : j + 1 + s = j + s + 1 := add_right_comm j 1 s
    simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,
      rimSet, next_index, ← hadd, ← ho j, ← ho (j + 1)]
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    let j : Anchor := k.cast hB - s
    have hkj : k = boundaryIndex D hB (j + s) := Fin.ext (by simp [j, boundaryIndex])
    rw [hkj, he] at hk
    exact ⟨j, Finset.map_injective _ hk.symm⟩
  · rintro ⟨j, hj⟩
    exact Finset.mem_image.mpr ⟨boundaryIndex D hB (j + s), Finset.mem_univ _,
      by simp [he, physicalEdge, hj]⟩

/-- Shifted candidate exit: any cyclically shifted 16-owner embedding whose
Voronoi edges lie in the candidate allowed-edge table forces `radius ≤ D.rho`. -/
theorem complete_angle_exit_of_edges_shifted {n : Nat} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (E : Site ≃ Fin D.m)
    (hB : D.B = 16) (s : Anchor)
    (ho : ShiftedOwnerOrder D E hB s) (he : PhysicalEdges D E) :
    radius ≤ D.rho := by
  by_cases hu : D.rho ≤ upperRadius
  · refine complete_angle_cech_exit (fun i => D.center (E i))
      (shiftedSwitchAngle D hB s) D.rho D.radius_nonneg ?_ ?_
      (shifted_measured_rim D E hB s ho) (actualChain D E)
      (actual_boundary_on_cycle D E hB (shifted_boundary_match D E hB s ho) he)
      (chain_support D E)
    · intro j
      rw [shifted_cyclicGap, measured_gap]
      exact mul_nonneg (by positivity)
        ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le
    · intro j
      rw [shifted_cyclicGap, measured_gap]
      exact physical_gap_cap D hu _
  · exact radius_lt_upperRadius.le.trans (le_of_lt (lt_of_not_ge hu))

/-- Direct contradiction form for a strict 30-disk competitor below `radius`. -/
theorem candidate_exit_contradiction_shifted
    (D : RadialStrictVoronoiCover 30 radius) (E : Site ≃ Fin D.m)
    (hB : D.B = 16) (s : Anchor)
    (ho : ShiftedOwnerOrder D E hB s) (he : PhysicalEdges D E) : False :=
  not_lt_of_ge (complete_angle_exit_of_edges_shifted D E hB s ho he) D.rho_lt

end
end DiskCovering.N30.Lower.Geometry.StarAreaReduction

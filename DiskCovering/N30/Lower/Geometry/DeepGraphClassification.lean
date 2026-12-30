module

public import DiskCovering.N30.Lower.Residual.Interface
public import DiskCovering.N30.Lower.Geometry.GraphTopology
public import DiskCovering.N30.Lower.Geometry.FixedScaleBridge
public import DiskCovering.N30.Lower.Geometry.StarAreaReduction
public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle

@[expose] public section

/-!
Voronoi deep-graph structural invariants, origin-enclosing chordless block
theorems (`OB1`–`OB3`), deep-star degree-cap deficit bounds, standalone
`m = 29` (`TwentyNine`) `-2 A_0` corollaries, and soundness bridges for the
frontend inequalities (`three_edge_cap`, `open_chain`, `ooo`, `gap1`, `gap2`,
`short_sep`, `three_span16`).

Uses the geometric classification modules and shared `VoronoiStarArea` / `VoronoiStarBudget` lemmas.
-/

namespace DiskCovering.N30.Lower.Geometry.DeepGraphClassification

open DiskCovering.N30.Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 S0 ResidualTarget rho_lt_upperRadius rho_ge_lower rho_pos
   inv_rho_lt_five boundary_add_eleven_le upperRadius_pos upperRadius_lt_quarter)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff site_decomposition face_count_euler
   edge_count_euler deep_nonempty shell_ge_seven)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledPolarGap lemma_B4_ccw_order)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction
  (A0 C1 A0_bounds A0_pos face_area_le_A0 face_deficit_nonneg
   capCharge lemma_2A_ge_two_excess lemma_2A_margin_transfer
   lemma_2B_numeric_constant lemma_2B_no_adjacent_deg4_deep)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (radialRho threeEdgeH open_chain_radial_product_ge)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget (IncidentFace)
open DiskCovering.Geometry.CentralPatch.CentralBarrier (deepSites)
open scoped BigOperators Classical

/-! ### Section 1: Deep-Graph Invariants and Conservation Laws -/

/-- Combinatorial summary parameters of a prepared strict cover in the residual
Voronoi triangulation classification:
- `m ∈ {29, 30}` actual sites, `B` boundary owners, `K` shell sites, `d` deep sites,
- `e1` single `OOO` outer ears, `e2` quadrilateral `OOO` caps, `a` attached leaves,
- `c1, c2` pure-shell pocket counts (`s_out = c1 + 2 c2`),
- `gMax` maximum `SOO` fan degree on the shell cycle. -/
structure K1GraphParams where
  m : ℕ
  B : ℕ
  K : ℕ
  d : ℕ
  e1 : ℕ
  e2 : ℕ
  a : ℕ
  c1 : ℕ
  c2 : ℕ
  gMax : ℕ
  deriving DecidableEq, Repr

/-- Valid combinatorial conservation invariants for `K1GraphParams` on a residual
strict competitor. -/
def ValidK1Params (p : K1GraphParams) : Prop :=
  (p.m = 29 ∨ p.m = 30) ∧
  (p.m = 29 → p.B ∈ ({16, 17, 18} : Finset ℕ)) ∧
  (p.m = 30 → p.B ∈ ({15, 16, 17, 18, 19} : Finset ℕ)) ∧
  p.m = p.B + p.K + p.d ∧
  1 ≤ p.d ∧
  7 ≤ p.K ∧
  p.B + 11 ≤ p.m ∧
  p.e1 + 2 * p.e2 + p.a ≤ p.B ∧
  p.c1 + 2 * p.c2 ≤ p.K

/-- Effective boundary length after excising `e1` single `OOO` ears and `e2`
quadrilateral `OOO` caps. -/
def K1GraphParams.effectiveB (p : K1GraphParams) : ℕ :=
  p.B - p.e1 - 2 * p.e2

/-- Total actual Voronoi face count `2m - B - 2`. -/
def K1GraphParams.totalFaces (p : K1GraphParams) : ℕ :=
  2 * p.m - p.B - 2

/-- Remaining face count after excising `e1` single `OOO` ears and `e2`
quadrilateral `OOO` caps (`e1 + 2 e2` removed faces). -/
def K1GraphParams.effectiveFaces (p : K1GraphParams) : ℕ :=
  p.totalFaces - p.e1 - 2 * p.e2

/-- Exact topological and Euler conservation laws directly on any
`D: RadialStrictVoronoiCover 30 radius` satisfying `ResidualTarget D`. -/
theorem residual_graph_conservation (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    D.m = D.B + shellCount D + deepCount D ∧
    1 ≤ deepCount D ∧
    7 ≤ shellCount D ∧
    11 ≤ shellCount D + deepCount D ∧
    D.faces.card + D.B + 2 = 2 * D.m ∧
    (voronoiEdges D.center).card + D.B + 3 = 3 * D.m := by
  have hU : D.rho < upperRadius := hT.1
  have hq : D.rho < 1 / 4 := hU.trans upperRadius_lt_quarter
  have hsd := site_decomposition D
  have hd1 := deep_nonempty D hq
  have hk7 := shell_ge_seven D hU
  have h11 := boundary_add_eleven_le D hU
  exact ⟨hsd, hd1, hk7, by omega, face_count_euler D, edge_count_euler D⟩

/-- Universal upper bound `deepCount D + D.B + 7 ≤ D.m` on the deep-site count. -/
theorem deepCount_le_m_sub_B_sub_seven (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    deepCount D + D.B + 7 ≤ D.m := by
  have hc := residual_graph_conservation D hT
  omega

/-- Exact `e1 + 2 e2 + a` boundary/face accounting for a valid `K1GraphParams`. -/
theorem validK1_effective_counts {p : K1GraphParams} (hp : ValidK1Params p) :
    p.effectiveB + p.e1 + 2 * p.e2 = p.B ∧
    p.effectiveFaces + p.e1 + 2 * p.e2 = 2 * p.m - p.B - 2 := by
  rcases hp with ⟨hm, _, _, _, _, _, h11, hea, _⟩
  unfold K1GraphParams.effectiveB K1GraphParams.effectiveFaces K1GraphParams.totalFaces
  omega

/-! ### Section 2: Origin-Enclosing Chordless Block Theorems (`OB1`–`OB3`) -/

noncomputable section

/-- **OB1 (exact chord barrier identity)**: for `Q > 4`, every point on an `SS`
chord of length `≤ 2` connecting sites at radius `≥ Q - 3` stays strictly outside
the disk of radius `Q - 4`. -/
theorem ob1_chord_barrier_gap {Q : ℝ} (hQ : 4 < Q) :
    (Q - 3) ^ 2 - 1 - (Q - 4) ^ 2 = 2 * Q - 8 ∧ 0 < 2 * Q - 8 := by
  constructor <;> linarith

/-- **OB1 (Euclidean segment barrier)**: any segment `[v, w]` with
`|v|, |w| ≥ Q - 3` (`Q > 4`) and `|v - w| ≤ 2` satisfies `|p|² > (Q - 4)²`
at every convex combination `p = (1 - t) v + t w` (`t ∈ [0, 1]`). -/
theorem ob1_segment_avoids_origin_disk {Q : ℝ} (hQ : 4 < Q)
    {v w : Point} (hv : (Q - 3) ^ 2 ≤ sqNorm v) (hw : (Q - 3) ^ 2 ≤ sqNorm w)
    (hdist : sqDist v w ≤ 4) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Q - 4) ^ 2 < sqNorm ((1 - t) * v.1 + t * w.1, (1 - t) * v.2 + t * w.2) := by
  have hid : sqNorm ((1 - t) * v.1 + t * w.1, (1 - t) * v.2 + t * w.2) =
      (1 - t) * sqNorm v + t * sqNorm w - t * (1 - t) * sqDist v w := by
    dsimp [sqNorm, sqDist]
    ring
  have hprod : t * (1 - t) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (t - 1 / 2)]
  have ht1_nn : 0 ≤ 1 - t := by linarith
  have h1 : (Q - 3) ^ 2 ≤ (1 - t) * sqNorm v + t * sqNorm w := by nlinarith
  have h2 : t * (1 - t) * sqDist v w ≤ 1 := by
    have hnn : 0 ≤ t * (1 - t) := mul_nonneg ht0 ht1_nn
    have hsd : 0 ≤ sqDist v w := by dsimp [sqDist]; positivity
    nlinarith
  have hgap := ob1_chord_barrier_gap hQ
  rw [hid]
  linarith

/-- **OB1 (`d ≥ 1` unconditional)**: every strict residual competitor has at least
one deep site. -/
theorem ob1_deep_ge_one (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) : 1 ≤ deepCount D :=
  (residual_graph_conservation D hT).2.1

/-- **OB2 (actual reciprocal scale band)**: every strict residual competitor has
`Q0 < 1 / D.rho < 5`. -/
theorem ob2_actual_scale_band (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    Q0 < 1 / D.rho ∧ 1 / D.rho < 5 := by
  have hpos : 0 < D.rho := rho_pos D
  have hU : D.rho < upperRadius := hT.1
  constructor
  · unfold Q0
    exact one_div_lt_one_div_of_lt hpos hU
  · exact inv_rho_lt_five D

/-- **OB2 (circle-density responsibility transfer exclusion)**:
if a `d = 1` responsible-owner partition `(s, v)` with `s` single-edge and `v`
multi-edge owners satisfies the strict transfer margin
`s * cs + v * cm + (B - s - v) * p * alpha < (1 + p) * π` while physical coverage
of the `Z`-circle demands `(1 + p) * π ≤ s * cs + v * cm + (B - s - v) * p * alpha`,
then `d = 1` is excluded. -/
theorem ob2_transfer_exclusion {B s v : ℕ} {cs cm p alpha : ℝ}
    (hphys : (1 + p) * Real.pi ≤
      (s : ℝ) * cs + (v : ℝ) * cm + ((B - s - v : ℕ) : ℝ) * p * alpha)
    (hcert : (s : ℝ) * cs + (v : ℝ) * cm + ((B - s - v : ℕ) : ℝ) * p * alpha <
      (1 + p) * Real.pi) : False :=
  not_lt_of_ge hphys hcert

/-- **OB3** upper bound on the total core winding sum of a chordless
origin-enclosing polygon of length `k` with `h` `SS`-chords and `j` transitions. -/
def ob3CoreWindingRHS (Q : ℝ) (k h j : ℕ) : ℝ :=
  let a0 := Real.arcsin (1 / (Q - 2))
  let b0 := Real.arcsin (1 / (Q - 3))
  let c0 := Real.arcsin (2 / (Q - 2))
  if h = 0 then (k : ℝ) * a0
  else if h = k then (k : ℝ) * b0
  else ((k - h - j : ℕ) : ℝ) * a0 + ((h - j : ℕ) : ℝ) * b0 + (j : ℝ) * c0

/-- **OB3 (pure winding exclusion)**: whenever `ob3CoreWindingRHS Q k h j < π`,
no origin-enclosing chordless core with parameters `(k, h, j)` can wind once
around the origin. -/
theorem ob3_winding_exclusion {Q : ℝ} {k h j : ℕ}
    (hwind : Real.pi ≤ ob3CoreWindingRHS Q k h j)
    (hlt : ob3CoreWindingRHS Q k h j < Real.pi) : False :=
  not_lt_of_ge hwind hlt

/-- **OB3 (weighted Cauchy-Schwarz radial-footprint bound)**:
if positive weights `w i > 0` and non-negative footprint half-angles `β i ≥ 0`
satisfy `∑ i ∈ Act, w i * κ * (β i)² ≤ gap` (`κ > 0`, `gap ≥ 0`), then
`∑ i ∈ Act, β i ≤ √((∑ i ∈ Act, (w i)⁻¹) * (gap / κ))`. -/
theorem ob3_cauchy_footprint_bound {ι : Type*} (Act : Finset ι)
    (w β : ι → ℝ) {κ gap : ℝ}
    (hw : ∀ i ∈ Act, 0 < w i) (hβ : ∀ i ∈ Act, 0 ≤ β i)
    (hκ : 0 < κ)
    (hquad : (∑ i ∈ Act, w i * κ * (β i) ^ 2) ≤ gap) :
    (∑ i ∈ Act, β i) ≤ Real.sqrt ((∑ i ∈ Act, (w i)⁻¹) * (gap / κ)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Act
    (fun i => (Real.sqrt (w i))⁻¹) (fun i => Real.sqrt (w i) * β i)
  have hlhs : (∑ i ∈ Act, (Real.sqrt (w i))⁻¹ * (Real.sqrt (w i) * β i)) =
      ∑ i ∈ Act, β i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hsq : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw i hi)).ne'
    field_simp [hsq]
  have hr1 : (∑ i ∈ Act, ((Real.sqrt (w i))⁻¹) ^ 2) = ∑ i ∈ Act, (w i)⁻¹ := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [inv_pow, Real.sq_sqrt (hw i hi).le]
  have hr2 : (∑ i ∈ Act, (Real.sqrt (w i) * β i) ^ 2) = ∑ i ∈ Act, w i * (β i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi).le]
  rw [hlhs, hr1, hr2] at hcs
  have hdiv : (∑ i ∈ Act, w i * (β i) ^ 2) ≤ gap / κ := by
    rw [le_div_iff₀ hκ]
    have hmul : (∑ i ∈ Act, w i * (β i) ^ 2) * κ = ∑ i ∈ Act, w i * κ * (β i) ^ 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _; ring
    linarith
  have hwinv_nn : 0 ≤ ∑ i ∈ Act, (w i)⁻¹ :=
    Finset.sum_nonneg fun i hi => inv_nonneg.mpr (hw i hi).le
  have hsq_le : (∑ i ∈ Act, β i) ^ 2 ≤ (∑ i ∈ Act, (w i)⁻¹) * (gap / κ) :=
    hcs.trans (mul_le_mul_of_nonneg_left hdiv hwinv_nn)
  have hsum_nn : 0 ≤ ∑ i ∈ Act, β i := Finset.sum_nonneg hβ
  have hrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq hsum_nn] at hrt

/-- **OB3 (Cauchy shared-owner exclusion)**: combining `ob3_cauchy_footprint_bound`
with the remaining `B - |Act|` owners capped at `α_0`. -/
theorem ob3_cauchy_exclusion {ι : Type*} (Act : Finset ι) (B : ℕ)
    (w β : ι → ℝ) {κ gap α0 : ℝ}
    (hw : ∀ i ∈ Act, 0 < w i) (hβ : ∀ i ∈ Act, 0 ≤ β i)
    (hκ : 0 < κ)
    (hquad : (∑ i ∈ Act, w i * κ * (β i) ^ 2) ≤ gap)
    (hfull : Real.pi ≤ (∑ i ∈ Act, β i) + ((B - Act.card : ℕ) : ℝ) * α0)
    (hcert : Real.sqrt ((∑ i ∈ Act, (w i)⁻¹) * (gap / κ)) +
      ((B - Act.card : ℕ) : ℝ) * α0 < Real.pi) : False := by
  have hbd := ob3_cauchy_footprint_bound Act w β hw hβ hκ hquad
  linarith

/-! ### Section 3: Deep-Star Degree-Cap Deficit (Directly on `VoronoiStarArea`) -/

/-- Exact star area-deficit lower bound for an interior vertex of degree `k`:
`def(k) = k (A_0 - sin(2π/k)(1 + cos(2π/k)))`. -/
def starDeficit (k : ℕ) : ℝ :=
  (k : ℝ) * (A0 - VoronoiStarArea.height (2 * Real.pi / (k : ℝ)))

theorem height_le_A0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    VoronoiStarArea.height t ≤ A0 := by
  have hsup := VoronoiStarArea.supporting (a := Real.pi / 3) (x := t)
    ⟨by positivity, le_rfl⟩ ht
  have hsl : VoronoiStarArea.slope (Real.pi / 3) = 0 := by
    unfold VoronoiStarArea.slope
    rw [Real.cos_pi_div_three]; norm_num
  have hh : VoronoiStarArea.height (Real.pi / 3) = A0 := by
    unfold VoronoiStarArea.height A0 VoronoiStarArea.A
    rw [Real.sin_pi_div_three, Real.cos_pi_div_three]; ring
  rw [hsl, hh, zero_mul, add_zero] at hsup
  exact hsup

theorem slope_nonneg_of_mem_Icc_pi_div_three {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (Real.pi / 3)) :
    0 ≤ VoronoiStarArea.slope a := by
  have hpi : a ≤ Real.pi := ha.2.trans (by linarith [Real.pi_pos])
  have hcos : 1 / 2 ≤ Real.cos a := by
    have h := Real.antitoneOn_cos ⟨ha.1, hpi⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ ha.2
    rwa [Real.cos_pi_div_three] at h
  unfold VoronoiStarArea.slope
  nlinarith

/-- **Star Degree-Cap Deficit Theorem**: for any interior site `z` of degree
`deg(z) ≥ k ≥ 6`, the combined area deficit of faces incident to `z` is at
least `starDeficit k * D.rho²`. Reuses `VoronoiStarArea.sum_affine` directly
using `VoronoiStarArea` directly. -/
theorem interior_star_deficit_lower {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {z : Fin D.m} (hz : z ∈ D.interiorSites) {k : ℕ} (hk6 : 6 ≤ k)
    (hdeg : k ≤ (neighbors D.center z).card) :
    starDeficit k * D.rho ^ 2 ≤
      ∑ f : IncidentFace D.center z, (A0 * D.rho ^ 2 - VoronoiStarArea.area f.val) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let a : ℝ := 2 * Real.pi / (k : ℝ)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha3 : a ≤ Real.pi / 3 := by
    dsimp [a]
    rw [div_le_div_iff₀ hk0 (by norm_num : (0 : ℝ) < 3)]
    have hk6R : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
    nlinarith [Real.pi_pos]
  have ha_mem : a ∈ Set.Icc (0 : ℝ) (Real.pi / 3) := ⟨ha0, ha3⟩
  let p := VoronoiStarArea.slope a
  let b := VoronoiStarArea.height a - p * a
  have hp_nn : 0 ≤ p := slope_nonneg_of_mem_Icc_pi_div_three ha_mem
  have hA_ge_h : VoronoiStarArea.height a ≤ A0 :=
    height_le_A0 a ⟨ha0, ha3.trans (by linarith [Real.pi_pos])⟩
  have hcoef : 0 ≤ A0 - b := by
    dsimp [b]
    nlinarith [mul_nonneg hp_nn ha0]
  have hdegR : (k : ℝ) ≤ ((neighbors D.center z).card : ℝ) := by exact_mod_cast hdeg
  have hturn : (k : ℝ) * a = 2 * Real.pi := by dsimp [a]; field_simp [hk0.ne']
  have hbud : starDeficit k ≤
      ((neighbors D.center z).card : ℝ) * (A0 - b) - p * (2 * Real.pi) := by
    unfold starDeficit
    have heq : (k : ℝ) * (A0 - VoronoiStarArea.height a) =
        (k : ℝ) * (A0 - b) - p * (2 * Real.pi) := by
      rw [← hturn]; dsimp [b]; ring
    have hmon := mul_le_mul_of_nonneg_right hdegR hcoef
    change (k : ℝ) * (A0 - VoronoiStarArea.height a) ≤ _
    linarith
  have hsum := VoronoiStarArea.sum_affine D.normalizedCover ((mem_interiorSites_iff D z).mp hz)
    p b (fun t ht => by dsimp only [b, p]; linarith [VoronoiStarArea.supporting ha_mem ht])
  exact (mul_le_mul_of_nonneg_right hbud (sq_nonneg D.rho)).trans hsum

/-- An interior star's deficit is bounded above by the global diagram deficit. -/
theorem interior_star_deficit_le_global {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (z : Fin D.m) :
    (∑ f : IncidentFace D.center z, (A0 * D.rho ^ 2 - VoronoiStarArea.area f.val)) ≤
      ∑ f : D.Face, (A0 * D.rho ^ 2 - VoronoiStarArea.area f) := by
  let S : Finset D.Face := Finset.univ.image (fun f : IncidentFace D.center z => f.val)
  have heq : (∑ f : IncidentFace D.center z, (A0 * D.rho ^ 2 - VoronoiStarArea.area f.val)) =
      ∑ f ∈ S, (A0 * D.rho ^ 2 - VoronoiStarArea.area f) := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Subtype.ext hab
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun f _ _ => face_deficit_nonneg D.normalizedCover f)

/-- **Global Deficit Degree Cap**: if the total Voronoi face deficit is at most
`D_upper * D.rho²` and `D_upper < starDeficit k` (`k ≥ 6`), then every interior
site has degree strictly less than `k`. -/
theorem interior_deg_lt_of_deficit_cap {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hρ : 0 < D.rho) {D_upper : ℝ}
    (hcap : (∑ f : D.Face, (A0 * D.rho ^ 2 - VoronoiStarArea.area f)) ≤ D_upper * D.rho ^ 2)
    {k : ℕ} (hk6 : 6 ≤ k) (hD : D_upper < starDeficit k)
    {z : Fin D.m} (hz : z ∈ D.interiorSites) :
    (neighbors D.center z).card < k := by
  by_contra hnot
  have hge : k ≤ (neighbors D.center z).card := Nat.le_of_not_lt hnot
  have h1 := (interior_star_deficit_lower D hz hk6 hge).trans (interior_star_deficit_le_global D z)
  have h2 := h1.trans hcap
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos hρ
  nlinarith

/-- **Pairwise Disjoint High-Degree Star Exclusion**: two interior sites whose
closed stars share no common face cannot simultaneously satisfy `deg ≥ k₁` and
`deg ≥ k₂` whenever `D_upper < starDeficit k₁ + starDeficit k₂`. -/
theorem disjoint_stars_excluded_of_deficit_cap {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hρ : 0 < D.rho) {D_upper : ℝ}
    (hcap : (∑ f : D.Face, (A0 * D.rho ^ 2 - VoronoiStarArea.area f)) ≤ D_upper * D.rho ^ 2)
    {z₁ z₂ : Fin D.m} (hz₁ : z₁ ∈ D.interiorSites) (hz₂ : z₂ ∈ D.interiorSites)
    (hdisj : ∀ f : D.Face, ¬ (z₁ ∈ f.val ∧ z₂ ∈ f.val))
    {k₁ k₂ : ℕ} (hk₁ : 6 ≤ k₁) (hk₂ : 6 ≤ k₂)
    (hd₁ : k₁ ≤ (neighbors D.center z₁).card) (hd₂ : k₂ ≤ (neighbors D.center z₂).card)
    (hD : D_upper < starDeficit k₁ + starDeficit k₂) : False := by
  let S₁ : Finset D.Face := Finset.univ.image (fun f : IncidentFace D.center z₁ => f.val)
  let S₂ : Finset D.Face := Finset.univ.image (fun f : IncidentFace D.center z₂ => f.val)
  have hdisjS : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.mp hf₁
    obtain ⟨g₂, _, hg₂⟩ := Finset.mem_image.mp hf₂
    exact hdisj g₁.val ⟨g₁.property, hg₂ ▸ g₂.property⟩
  have heq₁ : (∑ f : IncidentFace D.center z₁, (A0 * D.rho ^ 2 - VoronoiStarArea.area f.val)) =
      ∑ f ∈ S₁, (A0 * D.rho ^ 2 - VoronoiStarArea.area f) := by
    rw [Finset.sum_image]; intro a _ b _ h; exact Subtype.ext h
  have heq₂ : (∑ f : IncidentFace D.center z₂, (A0 * D.rho ^ 2 - VoronoiStarArea.area f.val)) =
      ∑ f ∈ S₂, (A0 * D.rho ^ 2 - VoronoiStarArea.area f) := by
    rw [Finset.sum_image]; intro a _ b _ h; exact Subtype.ext h
  have h1 := interior_star_deficit_lower D hz₁ hk₁ hd₁
  have h2 := interior_star_deficit_lower D hz₂ hk₂ hd₂
  rw [heq₁] at h1
  rw [heq₂] at h2
  have hunion : (∑ f ∈ S₁ ∪ S₂, (A0 * D.rho ^ 2 - VoronoiStarArea.area f)) ≤
      ∑ f : D.Face, (A0 * D.rho ^ 2 - VoronoiStarArea.area f) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun f _ _ => face_deficit_nonneg D.normalizedCover f)
  rw [Finset.sum_union hdisjS] at hunion
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos hρ
  nlinarith

/-- Certified lower bound on the single `deg = 4` deep-star deficit constant
`8 A_0 - 4 C_1 > 1.7903`. -/
theorem single_deg4_deficit_gt : (17902 / 10000 : ℝ) < 8 * A0 - 4 * C1 := by
  unfold C1
  linarith [A0_bounds.1]

end

/-! ### Section 4: Pure-Kernel `FixedIv` Bounds for `starDeficit 7` and `Δ_45` -/

/-- Certified 1-ULP `FixedIv` enclosure of `√3` at scale `S = 2^64`. -/
def sqrt3Iv : FixedIv := ⟨31950697969885030203, 31950697969885030204⟩

/-- Certified outward `FixedIv` enclosure of `A_0 = 3 √3 / 4`. -/
def a0Iv : FixedIv :=
  FixedIv.divPosInt (FixedIv.scaleInt 3 sqrt3Iv) 4

/-- Computable lower bound on `starDeficit k` at fixed scale `S = 2^64`. -/
def starDeficitLo (k : Nat) : Int :=
  if k == 0 then 0
  else
    let th := FixedIv.divPosInt FixedIv.twoPi (k : Int)
    let h := FixedIv.mul (FixedIv.sin th) (FixedIv.add FixedIv.one (FixedIv.cos th))
    (FixedIv.scaleInt (k : Int) (FixedIv.sub a0Iv h)).lo

/-- Computable lower bound on `Δ_45 = 7 A_0 - 5 cot(π / 5)` at scale `S = 2^64`. -/
def delta45Lo : Int :=
  let pi5 := FixedIv.divPosInt FixedIv.pi 5
  match FixedIv.div (FixedIv.cos pi5) (FixedIv.sin pi5) with
  | some cot5 => (FixedIv.sub (FixedIv.scaleInt 7 a0Iv) (FixedIv.scaleInt 5 cot5)).lo
  | none => -100 * S

theorem sqrt3Iv_contains : sqrt3Iv.Contains (Real.sqrt 3) := by
  rw [FixedIv.contains_iff_mul]
  dsimp [sqrt3Iv, S]
  norm_cast
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor
  · have h1 : (31950697969885030203 : ℝ) ^ 2 ≤ (18446744073709551616 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, hsq]; norm_num
    nlinarith
  · have h2 : (18446744073709551616 * Real.sqrt 3) ^ 2 ≤ (31950697969885030204 : ℝ) ^ 2 := by
      rw [mul_pow, hsq]; norm_num
    nlinarith

theorem a0Iv_contains : a0Iv.Contains A0 := by
  unfold a0Iv
  have hmul : (FixedIv.scaleInt 3 sqrt3Iv).Contains (3 * Real.sqrt 3) := by
    simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 3 sqrt3Iv_contains
  have hdiv := FixedIv.divPosInt_contains (by decide : (0 : Int) < 4) hmul
  unfold A0 VoronoiStarArea.A
  simpa only [Int.cast_ofNat] using hdiv

theorem starDeficitLo_sound {k : Nat} (hk : 0 < k) :
    (starDeficitLo k : ℝ) / (S : ℝ) ≤ starDeficit k := by
  have hne : (k == 0) = false := by cases k with | zero => omega | succ _ => rfl
  unfold starDeficitLo starDeficit VoronoiStarArea.height
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hkPos : (0 : Int) < (k : Int) := by exact_mod_cast hk
  have hth : (FixedIv.divPosInt FixedIv.twoPi (k : Int)).Contains (2 * Real.pi / (k : ℝ)) := by
    simpa only [Int.cast_natCast] using
      FixedIv.divPosInt_contains hkPos FixedIv.twoPi_contains
  have hh := FixedIv.mul_contains (FixedIv.sin_contains hth)
    (FixedIv.add_contains FixedIv.one_contains (FixedIv.cos_contains hth))
  have hsub := FixedIv.sub_contains a0Iv_contains hh
  have hsc := FixedIv.scaleInt_contains (k : Int) hsub
  simpa only [Int.cast_natCast] using hsc.1

theorem starDeficitLo_seven_gt : S / 5 < starDeficitLo 7 := by
  decide +kernel

theorem starDeficit_seven_gt_fifth : (1 / 5 : ℝ) < starDeficit 7 := by
  have h1 := starDeficitLo_sound (k := 7) (by decide)
  have h2 : (1 / 5 : ℝ) < (starDeficitLo 7 : ℝ) / (S : ℝ) := by
    have hlt : ((S / 5 : Int) : ℝ) < (starDeficitLo 7 : ℝ) := by exact_mod_cast starDeficitLo_seven_gt
    have hS5 : (S : ℝ) / 5 ≤ ((S / 5 : Int) : ℝ) + 1 := by
      have : S = 5 * (S / 5) + S % 5 := by decide +kernel
      have hmod : S % 5 < 5 := by decide +kernel
      have hS5R : (S : ℝ) = 5 * ((S / 5 : Int) : ℝ) + ((S % 5 : Int) : ℝ) := by exact_mod_cast this
      have hmodR : ((S % 5 : Int) : ℝ) < 5 := by exact_mod_cast hmod
      linarith
    have hStrict : S / 5 + 1 < starDeficitLo 7 := by decide +kernel
    have hStrictR : ((S / 5 : Int) : ℝ) + 1 < (starDeficitLo 7 : ℝ) := by exact_mod_cast hStrict
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5) S_pos_real]
    linarith
  exact h2.trans_le h1

/-! ### Section 5: Complete `m = 29` (`TwentyNine`) `-2 A_0` Corollaries (Standalone) -/

noncomputable section

/-- Exact five quadrilateral deficit thresholds (`Δ_44`, `Δ_44+`, `Δ_444`,
`Δ_444+`, `Δ_45`) used by the `m = 29, B = 16, e = 0` `no00` corollary. -/
def delta44 : ℝ := 9 * Real.sqrt 3 / 2 - 4
def delta44Plus : ℝ := 6 * Real.sqrt 3 - 19 / 3
def delta444 : ℝ := 8 * A0 - 4
def delta444Plus : ℝ := 10 * A0 - 19 / 3
def delta45 : ℝ := 7 * A0 - 5 * (Real.cos (Real.pi / 5) / Real.sin (Real.pi / 5))

theorem delta45Lo_gt : 22 * S / 10 < delta45Lo := by
  decide +kernel

theorem delta45_gt : (22 / 10 : ℝ) < delta45 := by
  have hgt : 22 * S / 10 < delta45Lo := delta45Lo_gt
  unfold delta45Lo at hgt
  set pi5 := FixedIv.divPosInt FixedIv.pi 5
  cases hdiv : FixedIv.div (FixedIv.cos pi5) (FixedIv.sin pi5) with
  | none =>
    simp only [hdiv] at hgt
    exfalso
    have : ¬ (22 * S / 10 < -100 * S) := by decide +kernel
    exact this hgt
  | some cot5 =>
    simp only [hdiv] at hgt
    have hpi5 : pi5.Contains (Real.pi / 5) := by
      simpa only [Int.cast_ofNat] using
        FixedIv.divPosInt_contains (by decide : (0 : Int) < 5) FixedIv.pi_contains
    have hcot := (FixedIv.div_contains hdiv (FixedIv.cos_contains hpi5) (FixedIv.sin_contains hpi5)).1
    have h7 : (FixedIv.scaleInt 7 a0Iv).Contains (7 * A0) := by
      simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 7 a0Iv_contains
    have h5 : (FixedIv.scaleInt 5 cot5).Contains (5 * (Real.cos (Real.pi / 5) / Real.sin (Real.pi / 5))) := by
      simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 5 hcot
    have hsub := FixedIv.sub_contains h7 h5
    have h22 : (22 / 10 : ℝ) < ((FixedIv.sub (FixedIv.scaleInt 7 a0Iv) (FixedIv.scaleInt 5 cot5)).lo : ℝ) / (S : ℝ) := by
      have hStrict : 22 * S / 10 + 1 < (FixedIv.sub (FixedIv.scaleInt 7 a0Iv) (FixedIv.scaleInt 5 cot5)).lo := by
        have hgap : 22 * S / 10 + 1 < delta45Lo := by decide +kernel
        unfold delta45Lo at hgap
        simpa [pi5, hdiv] using hgap
      have hdivS : (22 : ℝ) * (S : ℝ) / 10 ≤ ((22 * S / 10 : Int) : ℝ) + 1 := by
        have hmod : (22 * S) % 10 < 10 := by decide +kernel
        have hdeq : 22 * S = 10 * (22 * S / 10) + (22 * S) % 10 := by decide +kernel
        have hdeqR : (22 : ℝ) * (S : ℝ) = 10 * ((22 * S / 10 : Int) : ℝ) + (((22 * S) % 10 : Int) : ℝ) := by
          exact_mod_cast hdeq
        have hmodR : (((22 * S) % 10 : Int) : ℝ) < 10 := by exact_mod_cast hmod
        linarith
      have hStrictR : ((22 * S / 10 : Int) : ℝ) + 1 <
          ((FixedIv.sub (FixedIv.scaleInt 7 a0Iv) (FixedIv.scaleInt 5 cot5)).lo : ℝ) := by
        exact_mod_cast hStrict
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 10) S_pos_real]
      linarith
    exact h22.trans_le hsub.1

/-- **Exact `m = 29` `-2 A_0` Deficit Shift Theorem**:
Because `F(29, B) = 2 * 29 - B - 2 = F(30, B) - 2`, any outer-area lower bound
at scale `U_30` yielding a `30`-site deficit cap `D30` automatically yields
the tighter deficit cap `D30 - 2 * A0` for every `29`-site cover `D` with the
same boundary length `B`. -/
theorem twentyNine_deficit_shift (D : RadialStrictVoronoiCover 30 radius)
    (hm29 : D.m = 29) (hB : D.B ≤ 18) {L_out D30 : ℝ}
    (hArea : L_out * D.rho ^ 2 ≤ ∑ f : D.Face, VoronoiStarArea.area f)
    (hCap30 : ((2 * 30 - D.B - 2 : ℕ) : ℝ) * A0 - L_out ≤ D30) :
    (∑ f : D.Face, (A0 * D.rho ^ 2 - VoronoiStarArea.area f)) ≤
      (D30 - 2 * A0) * D.rho ^ 2 := by
  have heuler := face_count_euler D
  have hcard : D.faces.card = 2 * 29 - D.B - 2 := by omega
  have hshift : (D.faces.card : ℝ) = ((2 * 30 - D.B - 2 : ℕ) : ℝ) - 2 := by
    have hnat : D.faces.card + 2 = 2 * 30 - D.B - 2 := by omega
    have hcast : (D.faces.card : ℝ) + 2 = ((2 * 30 - D.B - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hFintype : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hFintype, nsmul_eq_mul, hshift]
  have hmul : ((((2 * 30 - D.B - 2 : ℕ) : ℝ) - 2) * A0 - L_out) * D.rho ^ 2 ≤
      (D30 - 2 * A0) * D.rho ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg D.rho)
  linarith

/-- **Corollary `201` (`m = 29, B = 17, e1 = 1` Degree Cap & No `deg = 4` Deep)**:
From the certified `30`-site `B = 17, e1 = 1` deficit cap `D30 = 277 / 100`,
the `-2 A_0` shift forces `D29 < 172 / 1000 < 1 / 5 < starDeficit 7` and
`D29 < 8 A_0 - 4 C_1`, certifying `deg(z) ≤ 6` for every interior site `z`
and excluding both single and adjacent `deg = 4` deep sites. -/
theorem twentyNine_b17_e1_deg_cap_and_no_deg4
    (D : RadialStrictVoronoiCover 30 radius)
    (hCap : (∑ f : D.Face, (A0 * D.rho ^ 2 - VoronoiStarArea.area f)) ≤
      ((277 / 100 : ℝ) - 2 * A0) * D.rho ^ 2) :
    (∀ z ∈ D.interiorSites, (neighbors D.center z).card ≤ 6) ∧
    ((277 / 100 : ℝ) - 2 * A0 < 8 * A0 - 4 * C1) ∧
    ((277 / 100 : ℝ) - 2 * A0 < 10 * A0 - 4 * C1) := by
  have hD_lt : (277 / 100 : ℝ) - 2 * A0 < 1 / 5 := by linarith [A0_bounds.1]
  have hD_lt7 : (277 / 100 : ℝ) - 2 * A0 < starDeficit 7 :=
    hD_lt.trans starDeficit_seven_gt_fifth
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hlt := interior_deg_lt_of_deficit_cap D (rho_pos D) hCap (by decide) hD_lt7 hz
    omega
  · linarith [single_deg4_deficit_gt]
  · linarith [lemma_2B_numeric_constant]

/-- **Corollary `202` (`m = 29, B = 16, e = 0` `no00` Quadrilateral Thresholds)**:
From any `30`-site `B = 16, e = 0` bound `D30 ≤ 3965 / 1000`, the `-2 A_0` shift
gives `D29 = D30 - 2 * A0` strictly below all five quadrilateral thresholds
`Δ_45, Δ_44, Δ_44+, Δ_444, Δ_444+`. -/
theorem twentyNine_b16_e0_beats_quad_thresholds {D30 : ℝ} (h30 : D30 ≤ 3965 / 1000) :
    let D29 := D30 - 2 * A0
    D29 < delta45 ∧ D29 < delta44 ∧ D29 < delta44Plus ∧ D29 < delta444 ∧ D29 < delta444Plus := by
  have hD29 : D30 - 2 * A0 < 137 / 100 := by linarith [A0_bounds.1]
  have hrt3 := DiskCovering.N30.Lower.Geometry.StarAreaReduction.sqrt_three_bounds.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hD29.trans (lt_trans (by norm_num) delta45_gt)
  · unfold delta44; linarith
  · unfold delta44Plus; linarith
  · unfold delta444; linarith [A0_bounds.1]
  · unfold delta444Plus; linarith [A0_bounds.1]

/-- **Corollary `203` (`m = 29, B = 17, d = 1, e1 = 1` Open-Chain Shift)**:
Exact background shift `bg_29 = bg_30 - 2 A_0` and `k* + c1 = 11` exclusion
for `k* ∈ {5, 6, 7, 8, 9}`. -/
theorem twentyNine_b17_d1_e1_open_chain_exclusion
    {lam bHi e1Cost c1Cost inc1Cost : ℝ} {kstar c1 : ℕ}
    (hbg : (39 : ℝ) * A0 - Real.pi * Q0 ^ 2 + 2 * Real.pi * lam + 17 * bHi <
      min (e1Cost + (c1 : ℝ) * c1Cost) (((c1 - 1 : ℕ) : ℝ) * c1Cost + inc1Cost) +
        starDeficit kstar)
    (hphys : min (e1Cost + (c1 : ℝ) * c1Cost) (((c1 - 1 : ℕ) : ℝ) * c1Cost + inc1Cost) +
        starDeficit kstar ≤
      (39 : ℝ) * A0 - Real.pi * Q0 ^ 2 + 2 * Real.pi * lam + 17 * bHi) : False :=
  not_lt_of_ge hphys hbg

/-! ### Section 6: Soundness Bridges for Frontend Inequalities -/

/-- **Three-Edge Cap (`s ≤ 2`) 1D Tangent Exclusion Bridge**:
combines the convex outer-arc lower bound `n * (h(δ) - h'(δ) δ)`, the short-cap
tangent `val - der * τ`, the shared-chain tax `κ_3 = 7/20`, and the global
`2π` slope term `2π c` against the remaining face budget
`(2m - B - m_cap - 3 - 2(sMax + 1)) A_0`. -/
theorem three_edge_cap_1d_exclusion {m B mCap sMax : ℕ}
    {hVal hDer delta capVal capDer tau cSlope : ℝ}
    (hphys : ((B - mCap : ℕ) : ℝ) * (hVal - hDer * delta) +
        (capVal - capDer * tau) + 2 * Real.pi * cSlope + 7 / 20 ≤
      ((2 * m - B - mCap - 3 - 2 * (sMax + 1) : ℕ) : ℝ) * A0)
    (hcert : ((2 * m - B - mCap - 3 - 2 * (sMax + 1) : ℕ) : ℝ) * A0 <
      ((B - mCap : ℕ) : ℝ) * (hVal - hDer * delta) +
        (capVal - capDer * tau) + 2 * Real.pi * cSlope + 7 / 20) : False :=
  not_lt_of_ge hphys hcert

/-- Exact Schur-complement chain recursion `X_k = (X_{k-1} x_k - 1) / (X_{k-1} + x_k)`
used by the weighted `open_chain` cap-cost verifier. -/
def schurChainStep (X x : ℝ) : ℝ := (X * x - 1) / (X + x)

/-- Exact cotangent addition law realized by `schurChainStep`. -/
theorem cot_add_eq_schurChainStep {α β : ℝ}
    (hsa : Real.sin α ≠ 0) (hsb : Real.sin β ≠ 0) (hsab : Real.sin (α + β) ≠ 0) :
    Real.cos (α + β) / Real.sin (α + β) =
      schurChainStep (Real.cos α / Real.sin α) (Real.cos β / Real.sin β) := by
  unfold schurChainStep
  rw [Real.cos_add, Real.sin_add]
  have hden : Real.sin α * Real.cos β + Real.cos α * Real.sin β ≠ 0 := by
    rwa [← Real.sin_add]
  field_simp [hsa, hsb, hden]
  ring

/-- Clean completing-the-square identity for the two-link Schur complement:
for `X + x > 0`, `X * u² + x * v² - (u - v)²`? Specifically:
`X * ℓ₁² + x * ℓ₂² ≥ ((X x - 1) / (X + x)) * (ℓ₁ + ℓ₂)²` when `ℓ₁² + ℓ₂²` coupled
via `X * (a - c)² + x * (c - b)²` is minimized over `c` (`c* = (Xa + xb)/(X+x)`):
`X (a - c)² + x (c - b)² = (X x / (X + x)) (a - b)² + (X + x) (c - c*)²`. -/
theorem schur_quadratic_min {X x a b c : ℝ} (hden : 0 < X + x) :
    (X * x / (X + x)) * (a - b) ^ 2 ≤ X * (a - c) ^ 2 + x * (c - b) ^ 2 := by
  have hid : X * (a - c) ^ 2 + x * (c - b) ^ 2 - (X * x / (X + x)) * (a - b) ^ 2 =
      (X + x) * (c - (X * a + x * b) / (X + x)) ^ 2 := by
    field_simp [hden.ne']
    ring
  have hnn : 0 ≤ (X + x) * (c - (X * a + x * b) / (X + x)) ^ 2 :=
    mul_nonneg hden.le (sq_nonneg _)
  linarith

/-- **`open_chain` `s ≥ 2` Exclusion Bridge (Lemma 2A + `log ρ` Convexity)**:
transfers a certified `s = 1` open-chain cap-cost margin `+ 2 A_0` to exclude
all `s ≥ 2` attached caps simultaneously, combined with M2's
`FaceAndRadialOracle.open_chain_radial_product_ge`. -/
theorem open_chain_s_ge_two_exclusion {baseCost bHi : ℝ} {h s : ℕ} (hs : 2 ≤ s)
    (hphys : capCharge baseCost h s ≤ bHi)
    (hcert : bHi < capCharge baseCost h 1 + 2 * A0) : False :=
  not_lt_of_ge hphys (lemma_2A_margin_transfer hs hcert)

/-- **`ooo` Pure Angle-Cap Exclusion (Wired Directly to `FixedScaleBridge.lemma_B4_ccw_order`)**:
if the `B` scaled polar gaps of `D` are bounded by `n_ord` ordinary gaps `≤ 2 α_0`
and `n_cut` cut-chord gaps `≤ β_0`, while `n_ord * (2 α_0) + n_cut * β_0 < 2π`,
then `D` cannot exist. -/
theorem ooo_angle_cap_impossible (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {nOrd nCut : ℕ} {α0 β0 : ℝ}
    (hsumLe : (∑ k : Fin D.B, scaledPolarGap D k) ≤
      (nOrd : ℝ) * (2 * α0) + (nCut : ℝ) * β0)
    (hcert : (nOrd : ℝ) * (2 * α0) + (nCut : ℝ) * β0 < 2 * Real.pi) : False := by
  have h2pi := (lemma_B4_ccw_order D hU).2.2.2
  linarith

/-- **`ooo` `p = 0` Convex Cut-Chord Area Exclusion Bridge**. -/
theorem ooo_p0_area_exclusion {nOrd nCut fRem : ℕ}
    {hVal hDer tau eVal eDer v cSlope minGap : ℝ}
    (hphys : (nOrd : ℝ) * (hVal - hDer * tau) + (nCut : ℝ) * (eVal - eDer * v) +
        2 * Real.pi * cSlope ≤ (fRem : ℝ) * A0)
    (hmin : 0 ≤ minGap)
    (hcert : (fRem : ℝ) * A0 + minGap <
      (nOrd : ℝ) * (hVal - hDer * tau) + (nCut : ℝ) * (eVal - eDer * v) +
        2 * Real.pi * cSlope) : False := by
  linarith

/-- **Short-Separator & Two-Leaf (`B = 16`, `B = 17`) Exclusion Bridge**. -/
theorem short_sep_area_exclusion {fRem : ℕ} {lowerBound minGap : ℝ}
    (hphys : lowerBound ≤ (fRem : ℝ) * A0)
    (hmin : 0 ≤ minGap)
    (hcert : (fRem : ℝ) * A0 + minGap < lowerBound) : False := by
  linarith

/-- **`gap2` (`B = 16, e = 0, a = 0, K = 12, d = 2`) `deg_D = 4` Exclusion Bridge**. -/
theorem gap2_b16_k12_d2_deg4_exclusion {outerLower Jp p charge : ℝ}
    (hphys : outerLower + 2 * Real.pi * p + (6 * A0 - 2 * C1 - 2 * charge) ≤
      30 * A0 + 12 * Jp)
    (hcert : 30 * A0 + 12 * Jp + 1 / 125 <
      outerLower + 2 * Real.pi * p + (6 * A0 - 2 * C1 - 2 * charge)) : False := by
  linarith

end
end DiskCovering.N30.Lower.Geometry.DeepGraphClassification

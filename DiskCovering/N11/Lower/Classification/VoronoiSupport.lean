module

public import DiskCovering.N11.Lower.Classification.WeakCensusInput
public import DiskCovering.N11.Lower.Classification.RadialGPAdapter
public import DiskCovering.N11.Lower.Classification.VoronoiFaceTable
public import DiskCovering.N11.Lower.Classification.Frontier.SupportCore
public import DiskCovering.Geometry.UnitDiskVoronoi.Boundary
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle
public import DiskCovering.Geometry.UnitDiskVoronoi.Graph

@[expose] public section

set_option maxHeartbeats 1000000

namespace DiskCovering.N11.Lower.Classification.ProofTasks
open Root (upper)
open Geometry.Circle (CircularCap)
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve cross dot length sqNorm sqNorm_nonneg unitDisk_iff vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell closest_cell_exists unitBoundaryCells)

open DiskCovering
open Root
open DiskCovering.N11.Lower.Classification.Classification11
open Frontier.FrontierSupport11
open Geometry.UnitDiskVoronoi
open scoped Topology

noncomputable section

/-! Actual Voronoi contacts, supporting extrema, and the face/owner event bound. -/

/-- Radial normalization followed by a finite GP perturbation.  The index
type stays `Fin 11`; no subcover or private-point premise is used. -/
theorem strictCoverRadialPreparation11
    {centers : Fin 11 → Point} {r : ℝ}
    (hcover : covers 11 centers r) (hsmall : r < radius) :
    ∃ (ρ : ℝ) (moved : Fin 11 → Point),
      r < ρ ∧ ρ < radius ∧ covers 11 moved ρ ∧
      (∀ i, sqNorm (moved i) < 1 - ρ ^ 2) ∧
      GeneralPosition11 moved :=
  DiskCovering.N11.Lower.Classification.RadialGPAdapter11.strict_cover_has_radially_normalized_gp_eleven
    hcover hsmall

/-- The same normalized cover already has all eleven full-dimensional
Voronoi cells, no-return cells, and either nine or ten boundary owners. -/
theorem strictCoverBoundaryCount11
    {centers : Fin 11 → Point} {r : ℝ}
    (hcover : covers 11 centers r) (hsmall : r < radius) :
    ∃ (ρ : ℝ) (moved : Fin 11 → Point),
      r < ρ ∧ ρ < radius ∧ covers 11 moved ρ ∧
      GeneralPosition11 moved ∧
      (∀ i, FullDimensionalCell moved i) ∧
      (∀ i A C, sqNorm A = 1 → sqNorm C = 1 →
        VoronoiCell moved i A → VoronoiCell moved i C →
        ∀ x, CircularCap A C x → VoronoiCell moved i x) ∧
      ((unitBoundaryCells moved).card = 9 ∨
        (unitBoundaryCells moved).card = 10) :=
  DiskCovering.N11.Lower.Classification.RadialGPAdapter11.strict_cover_eleven_two_families hcover hsmall

private def pairStrictRegion11 (centers : Fin 11 → Point)
    (i j : Fin 11) : Set Point :=
  ⋂ k : Fin 11, {q : Point | k = i ∨ k = j ∨
    (sqDist q (centers i) < sqDist q (centers k) ∧
      sqDist q (centers j) < sqDist q (centers k))}

private theorem circleParameter_frame11 {p : DiskCovering.N11.Lower.Classification.RadialCapCore.Point}
    (hp : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm p = 1) (t : ℝ) :
    DiskCovering.N11.Lower.Classification.RadialCapCore.frame p (DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t) =
      ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)) := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hpcoord : p.1 ^ 2 + p.2 ^ 2 = 1 := by
    simpa [DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm] using hp
  apply Prod.ext
  · dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.frame, DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter,
      DiskCovering.N11.Lower.Classification.RadialCapCore.scale, DiskCovering.N11.Lower.Classification.RadialCapCore.addPoint,
      DiskCovering.N11.Lower.Classification.RadialCapCore.rot90, DiskCovering.N11.Lower.Classification.RadialCapCore.dot]
    have hid : p.1 * (p.1 * (1 - t ^ 2) - 2 * t * p.2) +
        p.2 * ((1 - t ^ 2) * p.2 + 2 * t * p.1) =
        (1 - t ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
    field_simp [hden]
    nlinarith [hid, hpcoord]
  · dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.frame, DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter,
      DiskCovering.N11.Lower.Classification.RadialCapCore.scale, DiskCovering.N11.Lower.Classification.RadialCapCore.addPoint,
      DiskCovering.N11.Lower.Classification.RadialCapCore.rot90, DiskCovering.N11.Lower.Classification.RadialCapCore.dot]
    have hid : p.1 * ((1 - t ^ 2) * p.2 + 2 * t * p.1) -
        p.2 * (p.1 * (1 - t ^ 2) - 2 * t * p.2) =
        2 * t * (p.1 ^ 2 + p.2 ^ 2) := by ring
    field_simp [hden]
    linear_combination hid + 2 * t * hpcoord

private theorem circleParameter_injective11 {p : DiskCovering.N11.Lower.Classification.RadialCapCore.Point}
    (hp : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm p = 1) {s t : ℝ}
    (heq : DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p s =
      DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t) : s = t := by
  have hframe := congrArg (DiskCovering.N11.Lower.Classification.RadialCapCore.frame p) heq
  rw [circleParameter_frame11 hp s, circleParameter_frame11 hp t] at hframe
  have hfirst := congrArg Prod.fst hframe
  have hsecond := congrArg Prod.snd hframe
  have hsden : 1 + s ^ 2 ≠ 0 := by positivity
  have htden : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp [hsden, htden] at hfirst hsecond
  have hsq : s ^ 2 = t ^ 2 := by nlinarith [hfirst]
  have hmul : (s - t) * (1 - s * t) = 0 := by nlinarith [hsecond]
  by_contra hne
  have hfactor1 : (s - t) * (s + t) = 0 := by nlinarith [hsq]
  have hsum : s + t = 0 :=
    (mul_eq_zero.mp hfactor1).resolve_left (sub_ne_zero.mpr hne)
  have hprod : 1 - s * t = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have htEq : t = -s := by linarith [hsum]
  rw [htEq] at hprod
  nlinarith [sq_nonneg s]

private theorem circleParameter_continuous11 (p : Point) :
    Continuous (fun t : ℝ => DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t) := by
  have ht2 : Continuous (fun t : ℝ => t ^ 2) := by fun_prop
  have hden : Continuous (fun t : ℝ => 1 + t ^ 2) :=
    continuous_const.add ht2
  have hden0 : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := by
    intro t
    positivity
  have hscale : Continuous (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) :=
    continuous_const.div₀ hden hden0
  let f : ℝ → Point := fun t =>
    DiskCovering.N11.Lower.Classification.RadialCapCore.addPoint
      (DiskCovering.N11.Lower.Classification.RadialCapCore.scale (1 - t ^ 2) p)
      (DiskCovering.N11.Lower.Classification.RadialCapCore.scale (2 * t) (DiskCovering.N11.Lower.Classification.RadialCapCore.rot90 p))
  have hf : Continuous f := by
    change Continuous (fun t : ℝ => DiskCovering.N11.Lower.Classification.RadialCapCore.addPoint
      (DiskCovering.N11.Lower.Classification.RadialCapCore.scale (1 - t ^ 2) p)
      (DiskCovering.N11.Lower.Classification.RadialCapCore.scale (2 * t) (DiskCovering.N11.Lower.Classification.RadialCapCore.rot90 p)))
    fun_prop [DiskCovering.N11.Lower.Classification.RadialCapCore.addPoint,
      DiskCovering.N11.Lower.Classification.RadialCapCore.scale, DiskCovering.N11.Lower.Classification.RadialCapCore.rot90]
  change Continuous (fun t : ℝ =>
    ((1 / (1 + t ^ 2)) * (f t).1, (1 / (1 + t ^ 2)) * (f t).2))
  exact Continuous.prodMk
    (hscale.mul (continuous_fst.comp hf))
    (hscale.mul (continuous_snd.comp hf))

/-- The two-site owner really switches when the circle crosses their
bisector.  The rational circle chart keeps this local argument exact; the
strict comparisons to every other site persist on a common open interval. -/
theorem circleParameter_switch11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (hgp : GeneralPosition11 centers)
    (hwall : ∀ k, sqNorm (centers k) < 1 - ρ ^ 2)
    (i j : Fin 11) (hij : i ≠ j) (p : Point)
    (hp : sqNorm p = 1)
    (hpi : VoronoiCell centers i p) (hpj : VoronoiCell centers j p) :
    ∃ ε : ℝ, 0 < ε ∧
      DiskCovering.N11.Lower.Classification.RadialCapCore.dot
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
          (DiskCovering.N11.Lower.Classification.RadialCapCore.rot90 p) ≠ 0 ∧
      (0 < DiskCovering.N11.Lower.Classification.RadialCapCore.dot
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
          (DiskCovering.N11.Lower.Classification.RadialCapCore.rot90 p) →
        (∀ t, 0 < t → |t| < ε →
          VoronoiCell centers j (DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t) ∧
            ¬ VoronoiCell centers i (DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t)) ∧
        (∀ t, t < 0 → |t| < ε →
          VoronoiCell centers i (DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t) ∧
            ¬ VoronoiCell centers j (DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t))) ∧
      (DiskCovering.N11.Lower.Classification.RadialCapCore.dot
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
          (DiskCovering.N11.Lower.Classification.RadialCapCore.rot90 p) < 0 →
        (∀ t, 0 < t → |t| < ε →
          VoronoiCell centers i (DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t) ∧
            ¬ VoronoiCell centers j (DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t)) ∧
        (∀ t, t < 0 → |t| < ε →
          VoronoiCell centers j (DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t) ∧
            ¬ VoronoiCell centers i (DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t))) := by
  classical
  let n : DiskCovering.N11.Lower.Classification.RadialCapCore.Point :=
    DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i)
  let g : ℝ := DiskCovering.N11.Lower.Classification.RadialCapCore.dot n (DiskCovering.N11.Lower.Classification.RadialCapCore.rot90 p)
  let d : ℝ := DiskCovering.N11.Lower.Classification.RadialCapCore.dot n p
  have hinj := hgp.1
  have hcenters : centers i ≠ centers j := fun heq => hij (hinj heq)
  have hiwall : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm (centers i) < 1 := by
    have this := hwall i
    change DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm (centers i) < 1 - ρ ^ 2 at this
    nlinarith [sq_nonneg ρ]
  have hjwall : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm (centers j) < 1 := by
    have this := hwall j
    change DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm (centers j) < 1 - ρ ^ 2 at this
    nlinarith [sq_nonneg ρ]
  have hsecat := DiskCovering.N11.Lower.Classification.RadialCapCore.bisector_strict_secant
    (centers i) (centers j) hiwall hjwall hcenters
  have htie : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers i) =
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers j) := by
    exact le_antisymm (hpi.2 j) (hpj.2 i)
  have hbisector := (DiskCovering.N11.Lower.Classification.RadialCapCore.equidistance_iff_bisector
    p (centers i) (centers j)).mp htie
  have hnsq : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm n =
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist (centers i) (centers j) := by
    dsimp [n, DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist,
      DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint]
    ring
  have hsec : d ^ 2 < DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm n := by
    have hbisD : 2 * d = DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm (centers j) -
        DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm (centers i) := by simpa [d, n] using hbisector
    rw [hnsq]
    nlinarith [hsecat, hbisD]
  have hg : g ≠ 0 := by
    dsimp [g, d, n]
    exact DiskCovering.N11.Lower.Classification.RadialCapCore.strict_secant_tangent_coefficient_ne_zero
      (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i)) p
      (DiskCovering.N11.Lower.Classification.RadialCapCore.dot
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i)) p)
      hp rfl hsec
  have hstrictI : ∀ k, k ≠ i → k ≠ j →
      sqDist p (centers i) < sqDist p (centers k) := by
    intro k hki hkj
    have hne : sqDist p (centers i) ≠ sqDist p (centers k) := by
      intro heq
      have hik : i ≠ k := by intro h; exact hki h.symm
      have hjk : j ≠ k := by intro h; exact hkj h.symm
      have hboundary : Geometry.Basic.BoundaryCircumcenter
          (centers i) (centers j) (centers k) :=
        ⟨p, hp, htie, heq⟩
      exact hgp.2.2.2 i j k hij hjk hik hboundary
    exact lt_of_le_of_ne (hpi.2 k) hne
  have hstrictJ : ∀ k, k ≠ i → k ≠ j →
      sqDist p (centers j) < sqDist p (centers k) := by
    intro k hki hkj
    have hne : sqDist p (centers j) ≠ sqDist p (centers k) := by
      intro heq
      have hki' : i ≠ k := by intro h; exact hki h.symm
      have hjk : j ≠ k := by intro h; exact hkj h.symm
      have hboundary : Geometry.Basic.BoundaryCircumcenter
          (centers i) (centers j) (centers k) :=
        ⟨p, hp, htie, htie.trans heq⟩
      exact hgp.2.2.2 i j k hij hjk hki' hboundary
    exact lt_of_le_of_ne (hpj.2 k) hne
  let S := pairStrictRegion11 centers i j
  have hopen : IsOpen S := by
    dsimp [S, pairStrictRegion11]
    apply isOpen_iInter_of_finite
    intro k
    by_cases hki : k = i
    · simp [hki]
    · by_cases hkj : k = j
      · simp [hkj]
      · have hdist (l : Fin 11) :
          Continuous (fun q : Point => sqDist q (centers l)) := by
          fun_prop [sqDist, vsub, sqNorm]
        have h1 : IsOpen {q : Point |
            sqDist q (centers i) < sqDist q (centers k)} :=
          isOpen_lt (hdist i) (hdist k)
        have h2 : IsOpen {q : Point |
            sqDist q (centers j) < sqDist q (centers k)} :=
          isOpen_lt (hdist j) (hdist k)
        have h12 : IsOpen
            ({q : Point | sqDist q (centers i) < sqDist q (centers k)} ∩
              {q : Point | sqDist q (centers j) < sqDist q (centers k)}) :=
          h1.inter h2
        have hset : {q : Point |
            sqDist q (centers i) < sqDist q (centers k) ∧
              sqDist q (centers j) < sqDist q (centers k)} =
            {q : Point | sqDist q (centers i) < sqDist q (centers k)} ∩
              {q : Point | sqDist q (centers j) < sqDist q (centers k)} := by
          ext q
          simp
        have h12' : IsOpen {q : Point |
            sqDist q (centers i) < sqDist q (centers k) ∧
              sqDist q (centers j) < sqDist q (centers k)} := by
          rw [hset]
          exact h12
        simpa [hki, hkj] using h12'
  have hpS : p ∈ S := by
    apply Set.mem_iInter.mpr
    intro k
    by_cases hki : k = i
    · exact Or.inl hki
    · by_cases hkj : k = j
      · exact Or.inr (Or.inl hkj)
      · exact Or.inr (Or.inr ⟨hstrictI k hki hkj, hstrictJ k hki hkj⟩)
  let q : ℝ → Point := fun t =>
    DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t
  have hqcont : Continuous q := by
    change Continuous (fun t : ℝ => DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t)
    exact circleParameter_continuous11 p
  have hqzero : q 0 = p := by
    exact DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter_zero p
  have hpre : q ⁻¹' S ∈ 𝓝 (0 : ℝ) := by
    have hqopen : IsOpen (q ⁻¹' S) := hopen.preimage hqcont
    apply hqopen.mem_nhds
    change q 0 ∈ S
    rw [hqzero]
    exact hpS
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let εs := |g| / (2 * (|d| + 1))
  have hεs : 0 < εs := by
    dsimp [εs]
    exact div_pos (abs_pos.mpr hg) (by positivity)
  let ε := min δ εs
  have hε : 0 < ε := lt_min hδ hεs
  have hcoeff (t : ℝ) (ht : |t| < εs) :
      (0 < g → 0 < g - t * d) ∧ (g < 0 → g - t * d < 0) := by
    have hden : 0 < 2 * (|d| + 1) := by positivity
    have hbound : |t| * (2 * (|d| + 1)) < |g| := by
      exact (lt_div_iff₀ hden).mp (by simpa [εs] using ht)
    have hprod : |t * d| < |g| / 2 := by
      rw [abs_mul]
      have haux : |t| * (|d| + 1) < |g| / 2 := by
        nlinarith [hbound]
      have hle : |t| * |d| ≤ |t| * (|d| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg d]) (abs_nonneg t)
      exact hle.trans_lt haux
    constructor
    · intro hgp
      rw [abs_of_pos hgp] at hprod
      have htd : t * d ≤ |t * d| := le_abs_self _
      nlinarith
    · intro hgn
      rw [abs_of_neg hgn] at hprod
      have htd : -|t * d| ≤ t * d := neg_abs_le _
      nlinarith
  have hdeltaFormula (t : ℝ) :
      (1 + t ^ 2) *
          (sqDist (q t) (centers i) - sqDist (q t) (centers j)) =
        4 * t * (g - t * d) := by
    change (1 + t ^ 2) *
        (DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist (q t) (centers i) -
          DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist (q t) (centers j)) =
      4 * t * (g - t * d)
    have hqi := DiskCovering.N11.Lower.Classification.RadialCapCore.distance_difference_affine
      (q t) (centers i) (centers j)
    have hpi := DiskCovering.N11.Lower.Classification.RadialCapCore.distance_difference_affine
      p (centers i) (centers j)
    have hline := DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter_line_difference n p t
    have hdiff : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist (q t) (centers i) -
        DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist (q t) (centers j) =
        2 * (DiskCovering.N11.Lower.Classification.RadialCapCore.dot n (q t) - DiskCovering.N11.Lower.Classification.RadialCapCore.dot n p) := by
      dsimp [n]
      dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist, DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm,
        DiskCovering.N11.Lower.Classification.RadialCapCore.dot, DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint] at hqi hpi ⊢
      have htie' := htie
      dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] at htie'
      nlinarith [hqi, hpi, htie']
    rw [hdiff]
    dsimp [g, d] at ⊢
    dsimp [n, DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint] at hline ⊢
    dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.dot] at hline ⊢
    nlinarith [hline]
  have hunit (t : ℝ) : inUnitDisk (q t) := by
    apply (unitDisk_iff (q t)).2
    have hnorm := DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter_unit p hp t
    simpa [Geometry.Basic.sqNorm, DiskCovering.sqDist,
      DiskCovering.inUnitDisk, DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm,
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] using hnorm.le
  have hnear (t : ℝ) (ht : |t| < ε) :
      t ∈ Metric.ball (0 : ℝ) δ ∧ |t| < εs := by
    have htδ : |t| < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have htεs : |t| < εs := lt_of_lt_of_le ht (min_le_right _ _)
    have hball' : t ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq] using htδ
    exact ⟨hball', htεs⟩
  have hregion (t : ℝ) (ht : |t| < ε) :
      ∀ k, k ≠ i → k ≠ j →
        sqDist (q t) (centers i) < sqDist (q t) (centers k) ∧
        sqDist (q t) (centers j) < sqDist (q t) (centers k) := by
    obtain ⟨htball, _⟩ := hnear t ht
    have hmem := hball htball
    have hmem' : q t ∈ S := hmem
    intro k hki hkj
    have hk := (Set.mem_iInter.mp hmem' k)
    rcases hk with heq | heq | hstrict
    · exact (hki heq).elim
    · exact (hkj heq).elim
    · exact hstrict
  have hDeltaPos (t : ℝ) (htpos : 0 < t) (ht : |t| < ε)
      (hgpos : 0 < g) :
      0 < sqDist (q t) (centers i) - sqDist (q t) (centers j) := by
    obtain ⟨_, htεs⟩ := hnear t ht
    have hc := (hcoeff t htεs).1 hgpos
    have hform := hdeltaFormula t
    have hfactor : 0 < 1 + t ^ 2 := by positivity
    nlinarith
  have hDeltaNeg (t : ℝ) (htneg : t < 0) (ht : |t| < ε)
      (hgpos : 0 < g) :
      sqDist (q t) (centers i) - sqDist (q t) (centers j) < 0 := by
    obtain ⟨_, htεs⟩ := hnear t ht
    have hc := (hcoeff t htεs).1 hgpos
    have hform := hdeltaFormula t
    have hfactor : 0 < 1 + t ^ 2 := by positivity
    nlinarith
  have hDeltaNeg' (t : ℝ) (htpos : 0 < t) (ht : |t| < ε)
      (hgne : g < 0) :
      sqDist (q t) (centers i) - sqDist (q t) (centers j) < 0 := by
    obtain ⟨_, htεs⟩ := hnear t ht
    have hc := (hcoeff t htεs).2 hgne
    have hform := hdeltaFormula t
    have hfactor : 0 < 1 + t ^ 2 := by positivity
    nlinarith
  have hDeltaPos' (t : ℝ) (htneg : t < 0) (ht : |t| < ε)
      (hgne : g < 0) :
      0 < sqDist (q t) (centers i) - sqDist (q t) (centers j) := by
    obtain ⟨_, htεs⟩ := hnear t ht
    have hc := (hcoeff t htεs).2 hgne
    have hform := hdeltaFormula t
    have hfactor : 0 < 1 + t ^ 2 := by positivity
    nlinarith
  have hcellI (t : ℝ) (ht : |t| < ε)
      (hji : sqDist (q t) (centers i) ≤ sqDist (q t) (centers j)) :
      VoronoiCell centers i (q t) := by
    refine ⟨hunit t, ?_⟩
    intro k
    by_cases hki : k = i
    · simp [hki]
    · by_cases hkj : k = j
      · simpa [hkj] using hji
      · exact (hregion t ht k hki hkj).1.le
  have hcellJ (t : ℝ) (ht : |t| < ε)
      (hij' : sqDist (q t) (centers j) ≤ sqDist (q t) (centers i)) :
      VoronoiCell centers j (q t) := by
    refine ⟨hunit t, ?_⟩
    intro k
    by_cases hkj : k = j
    · simp [hkj]
    · by_cases hki : k = i
      · simpa [hki] using hij'
      · exact (hregion t ht k hki hkj).2.le
  refine ⟨ε, hε, hg, ?_, ?_⟩
  · intro hgpos
    constructor
    · intro t htpos ht
      have hDelta := hDeltaPos t htpos ht hgpos
      have hjle : sqDist (q t) (centers j) ≤ sqDist (q t) (centers i) := by
        linarith
      refine ⟨hcellJ t ht hjle, ?_⟩
      intro hcell
      have hbad := hcell.2 j
      linarith

    · intro t htneg ht
      have hDelta := hDeltaNeg t htneg ht hgpos
      have hile : sqDist (q t) (centers i) ≤ sqDist (q t) (centers j) := by
        linarith
      refine ⟨hcellI t ht hile, ?_⟩
      intro hcell
      have hbad := hcell.2 i
      linarith
  · intro hgne
    constructor
    · intro t htpos ht
      have hDelta := hDeltaNeg' t htpos ht hgne
      have hile : sqDist (q t) (centers i) ≤ sqDist (q t) (centers j) := by
        linarith
      refine ⟨hcellI t ht hile, ?_⟩
      intro hcell
      have hbad := hcell.2 i
      linarith
    · intro t htneg ht
      have hDelta := hDeltaPos' t htneg ht hgne
      have hjle : sqDist (q t) (centers j) ≤ sqDist (q t) (centers i) := by
        linarith
      refine ⟨hcellJ t ht hjle, ?_⟩
      intro hcell
      have hbad := hcell.2 j
      linarith

/-- Every boundary owner contains more than one point of the unit circle.
At a tie, this follows from the actual two-site switch; at a strict owner,
it follows from openness of the strict Voronoi inequalities. -/
private theorem boundaryOwner_twoCirclePoints11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (hgp : GeneralPosition11 centers)
    (hwall : ∀ k, sqNorm (centers k) < 1 - ρ ^ 2)
    (i : Fin 11) (p : Point) (hp : sqNorm p = 1)
    (hcell : VoronoiCell centers i p) :
    ∃ a b : Point, a ≠ b ∧ sqNorm a = 1 ∧ sqNorm b = 1 ∧
      VoronoiCell centers i a ∧ VoronoiCell centers i b := by
  classical
  by_cases htie : ∃ j, j ≠ i ∧ sqDist p (centers i) = sqDist p (centers j)
  · obtain ⟨j, hji, hEq⟩ := htie
    have hjcell : VoronoiCell centers j p := by
      refine ⟨hcell.1, ?_⟩
      intro k
      calc
        sqDist p (centers j) = sqDist p (centers i) := hEq.symm
        _ ≤ sqDist p (centers k) := hcell.2 k
    obtain ⟨ε, hε, htan, hpositive, hnegative⟩ :=
      circleParameter_switch11 hgp hwall i j hji.symm p hp hcell hjcell
    let t₁ : ℝ := if 0 < DiskCovering.N11.Lower.Classification.RadialCapCore.dot
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
        (DiskCovering.N11.Lower.Classification.RadialCapCore.rot90 p) then -(ε / 3) else ε / 3
    let t₂ : ℝ := if 0 < DiskCovering.N11.Lower.Classification.RadialCapCore.dot
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
        (DiskCovering.N11.Lower.Classification.RadialCapCore.rot90 p) then -(ε / 2) else ε / 2
    have htne : t₁ ≠ t₂ := by
      by_cases hgpos : 0 < DiskCovering.N11.Lower.Classification.RadialCapCore.dot
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
          (DiskCovering.N11.Lower.Classification.RadialCapCore.rot90 p)
      · simp [t₁, t₂, hgpos]
        linarith
      · simp [t₁, t₂, hgpos]
        linarith
    have ht₁abs : |t₁| < ε := by
      by_cases hgpos : 0 < DiskCovering.N11.Lower.Classification.RadialCapCore.dot
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
          (DiskCovering.N11.Lower.Classification.RadialCapCore.rot90 p)
      · have heq : t₁ = -(ε / 3) := by simp [t₁, hgpos]
        rw [heq, abs_of_neg (by linarith : -(ε / 3) < 0)]
        linarith
      · have heq : t₁ = ε / 3 := by simp [t₁, hgpos]
        rw [heq, abs_of_pos (by linarith : 0 < ε / 3)]
        linarith
    have ht₂abs : |t₂| < ε := by
      by_cases hgpos : 0 < DiskCovering.N11.Lower.Classification.RadialCapCore.dot
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
          (DiskCovering.N11.Lower.Classification.RadialCapCore.rot90 p)
      · have heq : t₂ = -(ε / 2) := by simp [t₂, hgpos]
        rw [heq, abs_of_neg (by linarith : -(ε / 2) < 0)]
        linarith
      · have heq : t₂ = ε / 2 := by simp [t₂, hgpos]
        rw [heq, abs_of_pos (by linarith : 0 < ε / 2)]
        linarith
    let x := DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t₁
    let y := DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t₂
    have hxy : x ≠ y := by
      intro heq
      have hparam := circleParameter_injective11 hp heq
      exact htne hparam
    have hxcell : VoronoiCell centers i x := by
      by_cases hpos : 0 < DiskCovering.N11.Lower.Classification.RadialCapCore.dot
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
          (DiskCovering.N11.Lower.Classification.RadialCapCore.rot90 p)
      · have htneg : t₁ < 0 := by simp [t₁, hpos]; linarith
        exact ((hpositive hpos).2 t₁ htneg ht₁abs).1
      · have hneg : DiskCovering.N11.Lower.Classification.RadialCapCore.dot
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
          (DiskCovering.N11.Lower.Classification.RadialCapCore.rot90 p) < 0 := by
            by_contra hnot
            exact htan (le_antisymm (le_of_not_gt hpos) (le_of_not_gt hnot))
        have htpos : 0 < t₁ := by simp [t₁, hpos]; linarith
        exact ((hnegative hneg).1 t₁ htpos ht₁abs).1
    have hycell : VoronoiCell centers i y := by
      by_cases hpos : 0 < DiskCovering.N11.Lower.Classification.RadialCapCore.dot
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
          (DiskCovering.N11.Lower.Classification.RadialCapCore.rot90 p)
      · have htneg : t₂ < 0 := by simp [t₂, hpos]; linarith
        exact ((hpositive hpos).2 t₂ htneg ht₂abs).1
      · have hneg : DiskCovering.N11.Lower.Classification.RadialCapCore.dot
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i))
          (DiskCovering.N11.Lower.Classification.RadialCapCore.rot90 p) < 0 := by
            by_contra hnot
            exact htan (le_antisymm (le_of_not_gt hpos) (le_of_not_gt hnot))
        have htpos : 0 < t₂ := by simp [t₂, hpos]; linarith
        exact ((hnegative hneg).1 t₂ htpos ht₂abs).1
    have hxnorm : sqNorm x = 1 := by
      dsimp [x]
      simpa [Geometry.Basic.sqNorm, DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm] using
        DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter_unit p hp t₁
    have hynorm : sqNorm y = 1 := by
      dsimp [y]
      simpa [Geometry.Basic.sqNorm, DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm] using
        DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter_unit p hp t₂
    exact ⟨x, y, hxy, hxnorm, hynorm, hxcell, hycell⟩
  · have hstrict : ∀ j, j ≠ i →
        sqDist p (centers i) < sqDist p (centers j) := by
      intro j hji
      have hne : sqDist p (centers i) ≠ sqDist p (centers j) := by
        intro heq
        exact htie ⟨j, hji, heq⟩
      exact lt_of_le_of_ne (hcell.2 j) hne
    let S : Set Point :=
      ⋂ j : Fin 11, {q : Point | j = i ∨
        sqDist q (centers i) < sqDist q (centers j)}
    have hopen : IsOpen S := by
      dsimp [S]
      apply isOpen_iInter_of_finite
      intro j
      by_cases hji : j = i
      · simp [hji]
      · have hdist (k : Fin 11) :
          Continuous (fun q : Point => sqDist q (centers k)) := by
          fun_prop [sqDist, vsub, sqNorm]
        simpa [hji] using isOpen_lt (hdist i) (hdist j)
    have hpS : p ∈ S := by
      apply Set.mem_iInter.mpr
      intro j
      by_cases hji : j = i
      · exact Or.inl hji
      · exact Or.inr (hstrict j hji)
    let q : ℝ → Point := fun t =>
      DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t
    have hqcont : Continuous q := by
      change Continuous (fun t : ℝ => DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter p t)
      exact circleParameter_continuous11 p
    have hqzero : q 0 = p := DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter_zero p
    have hpre : q ⁻¹' S ∈ 𝓝 (0 : ℝ) := by
      have hqopen : IsOpen (q ⁻¹' S) := hopen.preimage hqcont
      apply hqopen.mem_nhds
      change q 0 ∈ S
      rw [hqzero]
      exact hpS
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
    let t₁ := δ / 3
    let t₂ := δ / 2
    have ht₁ : 0 < t₁ ∧ |t₁| < δ := by
      dsimp [t₁]
      rw [abs_of_pos (by linarith : 0 < δ / 3)]
      constructor <;> linarith
    have ht₂ : 0 < t₂ ∧ |t₂| < δ := by
      dsimp [t₂]
      rw [abs_of_pos (by linarith : 0 < δ / 2)]
      constructor <;> linarith
    have htne : t₁ ≠ t₂ := by dsimp [t₁, t₂]; linarith
    let x := q t₁
    let y := q t₂
    have hxy : x ≠ y := by
      intro heq
      have hparam := circleParameter_injective11 hp heq
      exact htne hparam
    have hcellAt (t : ℝ) (ht : |t| < δ) :
        VoronoiCell centers i (q t) := by
      have hmem := hball (by
        simpa [Metric.mem_ball, Real.dist_eq] using ht)
      have hqS : q t ∈ S := hmem
      refine ⟨?_, ?_⟩
      · apply (unitDisk_iff (q t)).2
        have hnorm := DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter_unit p hp t
        simpa [Geometry.Basic.sqNorm, DiskCovering.sqDist,
          DiskCovering.inUnitDisk, DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm,
          DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] using hnorm.le
      · intro j
        by_cases hji : j = i
        · simp [hji]
        · have hj := (Set.mem_iInter.mp hqS j)
          rcases hj with heq | hlt
          · exact (hji heq).elim
          · exact hlt.le
    have hxcell : VoronoiCell centers i x := by
      dsimp [x]
      exact hcellAt t₁ ht₁.2
    have hycell : VoronoiCell centers i y := by
      dsimp [y]
      exact hcellAt t₂ ht₂.2
    have hxnorm : sqNorm x = 1 := by
      dsimp [x, q]
      simpa [Geometry.Basic.sqNorm, DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm] using
        DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter_unit p hp t₁
    have hynorm : sqNorm y = 1 := by
      dsimp [y, q]
      simpa [Geometry.Basic.sqNorm, DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm] using
        DiskCovering.N11.Lower.Classification.RadialCapCore.circleParameter_unit p hp t₂
    exact ⟨x, y, hxy, hxnorm, hynorm, hxcell, hycell⟩

/-- Every boundary owner's lifted contact arc has positive length.  The
single-interval theorem supplies the closed arc; the local circle switch
rules out a degenerate singleton arc. -/
private theorem boundaryCell_positiveInterval11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (hcover : covers 11 centers ρ) (hρ : ρ < radius)
    (hgp : GeneralPosition11 centers)
    (hwall : ∀ k, sqNorm (centers k) < 1 - ρ ^ 2)
    (hnoReturn : ∀ i a b, sqNorm a = 1 → sqNorm b = 1 →
      VoronoiCell centers i a → VoronoiCell centers i b →
      ∀ x, CircularCap a b x → VoronoiCell centers i x)
    (i : Fin 11) (hi : i ∈ unitBoundaryCells centers) :
    ∃ anchor lo upper, anchor ∈ Set.Icc (0 : ℝ) 1 ∧
      VoronoiCell centers i (boundaryPoint11 anchor) ∧ lo < upper ∧
      upper - lo < (boundaryTurnCap11 : ℝ) ∧
      boundaryCellLiftedTurns11 centers i anchor = Set.Icc lo upper ∧
      ∀ u, u ∈ Set.Icc (0 : ℝ) 1 →
        VoronoiCell centers i (boundaryPoint11 u) →
        ∃ v, v ∈ Set.Icc lo upper ∧
          boundaryPoint11 v = boundaryPoint11 u := by
  obtain ⟨anchor, lo, upper, hanchorRange, hanchorCell, hle,
    hspan, hinterval, hrep⟩ :=
    DiskCovering.N11.Lower.Classification.Classification11.boundaryCell_contact_lies_in_one_lifted_interval
      centers hcover hρ hnoReturn i hi
  obtain ⟨a, b, hab, ha, hb, hca, hcb⟩ :=
    boundaryOwner_twoCirclePoints11 hgp hwall i
      (boundaryPoint11 anchor) (boundaryPoint11_sqNorm anchor) hanchorCell
  obtain ⟨ua, huaRange, huaEq⟩ := exists_boundary_turn_param11 ha
  obtain ⟨ub, hubRange, hubEq⟩ := exists_boundary_turn_param11 hb
  have hca' : VoronoiCell centers i (boundaryPoint11 ua) := by
    rw [huaEq]
    exact hca
  have hcb' : VoronoiCell centers i (boundaryPoint11 ub) := by
    rw [hubEq]
    exact hcb
  obtain ⟨va, hva, hvaEq⟩ := hrep ua huaRange hca'
  obtain ⟨vb, hvb, hvbEq⟩ := hrep ub hubRange hcb'
  have hvaA : boundaryPoint11 va = a := by rw [hvaEq, huaEq]
  have hvbB : boundaryPoint11 vb = b := by rw [hvbEq, hubEq]
  have hvaNe : va ≠ vb := by
    intro heq
    apply hab
    calc
      a = boundaryPoint11 va := hvaA.symm
      _ = boundaryPoint11 vb := by rw [heq]
      _ = b := hvbB
  have hloUpper : lo ≠ upper := by
    intro heq
    have hvaLo : va = lo := le_antisymm (by simpa [heq] using hva.2) hva.1
    have hvbLo : vb = lo := le_antisymm (by simpa [heq] using hvb.2) hvb.1
    exact hvaNe (hvaLo.trans hvbLo.symm)
  refine ⟨anchor, lo, upper, hanchorRange, hanchorCell,
    lt_of_le_of_ne hle hloUpper, hspan, hinterval, hrep⟩

abbrev BoundaryOwner11 (centers : Fin 11 → Point) :=
  {i : Fin 11 // i ∈ unitBoundaryCells centers}

structure BoundaryArcWitness11 (centers : Fin 11 → Point)
    (i : Fin 11) where
  anchor : ℝ
  lo : ℝ
  hi : ℝ
  anchor_range : anchor ∈ Set.Icc (0 : ℝ) 1
  anchor_cell : VoronoiCell centers i (boundaryPoint11 anchor)
  lo_lt_hi : lo < hi
  span_lt : hi - lo < (boundaryTurnCap11 : ℝ)
  interval_eq : boundaryCellLiftedTurns11 centers i anchor = Set.Icc lo hi
  contact_representative : ∀ u, u ∈ Set.Icc (0 : ℝ) 1 →
    VoronoiCell centers i (boundaryPoint11 u) →
    ∃ v, v ∈ Set.Icc lo hi ∧ boundaryPoint11 v = boundaryPoint11 u

private theorem boundaryArcWitness11_exists
    {centers : Fin 11 → Point} {ρ : ℝ}
    (hcover : covers 11 centers ρ) (hρ : ρ < radius)
    (hgp : GeneralPosition11 centers)
    (hwall : ∀ k, sqNorm (centers k) < 1 - ρ ^ 2)
    (hnoReturn : ∀ i A C, sqNorm A = 1 → sqNorm C = 1 →
      VoronoiCell centers i A → VoronoiCell centers i C →
      ∀ x, CircularCap A C x → VoronoiCell centers i x)
    (i : BoundaryOwner11 centers) :
    Nonempty (BoundaryArcWitness11 centers i.val) := by
  obtain ⟨anchor, lo, hi, hanchorRange, hanchorCell, hlohi,
    hspan, hinterval, hrep⟩ :=
    boundaryCell_positiveInterval11 hcover hρ hgp hwall hnoReturn i.val i.prop
  exact ⟨{
    anchor := anchor
    lo := lo
    hi := hi
    anchor_range := hanchorRange
    anchor_cell := hanchorCell
    lo_lt_hi := hlohi
    span_lt := hspan
    interval_eq := hinterval
    contact_representative := hrep
  }⟩

@[no_expose] noncomputable def boundaryArcWitness11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (hcover : covers 11 centers ρ) (hρ : ρ < radius)
    (hgp : GeneralPosition11 centers)
    (hwall : ∀ k, sqNorm (centers k) < 1 - ρ ^ 2)
    (hnoReturn : ∀ i A C, sqNorm A = 1 → sqNorm C = 1 →
      VoronoiCell centers i A → VoronoiCell centers i C →
      ∀ x, CircularCap A C x → VoronoiCell centers i x)
    (i : BoundaryOwner11 centers) : BoundaryArcWitness11 centers i.val :=
  Classical.choice
    (boundaryArcWitness11_exists hcover hρ hgp hwall hnoReturn i)

private def boundaryArcEndpoint11
    {centers : Fin 11 → Point} {i : Fin 11}
    (arc : BoundaryArcWitness11 centers i) (right : Bool) : Point :=
  boundaryPoint11 (if right then arc.hi else arc.lo)

theorem boundaryArcWitness11_anchor_mem
    {centers : Fin 11 → Point} {i : Fin 11}
    (arc : BoundaryArcWitness11 centers i) :
    arc.anchor ∈ Set.Icc arc.lo arc.hi := by
  rw [← arc.interval_eq]
  exact ⟨⟨by norm_num [boundaryTurnCap11],
    by norm_num [boundaryTurnCap11]⟩,
    by simpa [boundaryCellParamSet11] using arc.anchor_cell⟩

private theorem boundaryArcEndpoint11_cell
    {centers : Fin 11 → Point} {i : Fin 11}
    (arc : BoundaryArcWitness11 centers i) (right : Bool) :
    VoronoiCell centers i (boundaryArcEndpoint11 arc right) := by
  have hlo : arc.lo ∈ boundaryCellLiftedTurns11 centers i arc.anchor := by
    rw [arc.interval_eq]
    exact ⟨le_rfl, arc.lo_lt_hi.le⟩
  have hhi : arc.hi ∈ boundaryCellLiftedTurns11 centers i arc.anchor := by
    rw [arc.interval_eq]
    exact ⟨arc.lo_lt_hi.le, le_rfl⟩
  cases right with
  | false =>
      exact (by
        simpa [boundaryArcEndpoint11, boundaryCellLiftedTurns11,
          boundaryCellParamSet11] using hlo.2)
  | true =>
      exact (by
        simpa [boundaryArcEndpoint11, boundaryCellLiftedTurns11,
          boundaryCellParamSet11] using hhi.2)

private theorem boundaryArcEndpoint11_unit
    {centers : Fin 11 → Point} {i : Fin 11}
    (arc : BoundaryArcWitness11 centers i) (right : Bool) :
    sqNorm (boundaryArcEndpoint11 arc right) = 1 := by
  cases right <;> simp [boundaryArcEndpoint11, boundaryPoint11_sqNorm]

private theorem boundaryArcEndpoints11_ne
    {centers : Fin 11 → Point} {i : Fin 11}
    (arc : BoundaryArcWitness11 centers i) :
    boundaryArcEndpoint11 arc false ≠ boundaryArcEndpoint11 arc true := by
  intro heq
  have heq' : boundaryPoint11 arc.lo = boundaryPoint11 arc.hi := by
    simpa [boundaryArcEndpoint11] using heq
  have hdist : sqDist (boundaryPoint11 arc.lo) (boundaryPoint11 arc.hi) = 0 := by
    rw [heq']
    simp [sqDist]
  rw [boundaryPoint11_chord_sq] at hdist
  have hsin : Real.sin (Real.pi * (arc.lo - arc.hi)) = 0 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi * (arc.lo - arc.hi)))]
  have hcap : (boundaryTurnCap11 : ℝ) < 1 := by
    norm_num [boundaryTurnCap11]
  have hxlow : -Real.pi < Real.pi * (arc.lo - arc.hi) := by
    have hpi := Real.pi_pos
    nlinarith [arc.span_lt]
  have hxhigh : Real.pi * (arc.lo - arc.hi) < Real.pi := by
    have hpi := Real.pi_pos
    nlinarith [arc.lo_lt_hi]
  have hxzero := (Real.sin_eq_zero_iff_of_lt_of_lt hxlow hxhigh).mp hsin
  nlinarith [Real.pi_pos, arc.lo_lt_hi]

theorem boundaryPoint11_eq_sharedBoundaryPoint (u : ℝ) :
    boundaryPoint11 u = Geometry.UnitDiskVoronoi.boundaryPoint u := rfl

private theorem boundaryArcLeftEndpoint11_is_tie
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    {i : Fin 11} (arc : BoundaryArcWitness11 centers i) :
    boundaryArcEndpoint11 arc false ∈
      Geometry.UnitDiskVoronoi.boundaryTiePoints centers := by
  by_contra hnot
  have hnotShared : Geometry.UnitDiskVoronoi.boundaryPoint arc.lo ∉
      Geometry.UnitDiskVoronoi.boundaryTiePoints centers := by
    simpa [boundaryArcEndpoint11, boundaryPoint11_eq_sharedBoundaryPoint] using hnot
  have hfinite := Geometry.UnitDiskVoronoi.boundaryTiePoints_finite centers hgp.1
  have hopen : IsOpen ((Geometry.UnitDiskVoronoi.boundaryTiePoints centers)ᶜ) :=
    hfinite.isClosed.isOpen_compl
  have hcontinuous : Continuous (fun u : ℝ =>
      Geometry.UnitDiskVoronoi.boundaryPoint u) := by
    fun_prop [Geometry.UnitDiskVoronoi.boundaryPoint]
  have hpre : (fun u : ℝ => Geometry.UnitDiskVoronoi.boundaryPoint u) ⁻¹'
      ((Geometry.UnitDiskVoronoi.boundaryTiePoints centers)ᶜ) ∈ 𝓝 arc.lo := by
    apply (hopen.preimage hcontinuous).mem_nhds
    exact hnotShared
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hanchor := boundaryArcWitness11_anchor_mem arc
  have hmargin : 0 < arc.lo -
      (arc.anchor - (boundaryTurnCap11 : ℝ)) := by
    nlinarith [arc.span_lt, hanchor.2]
  let ε := min δ (arc.lo -
      (arc.anchor - (boundaryTurnCap11 : ℝ))) / 2
  have hminpos : 0 < min δ
      (arc.lo - (arc.anchor - (boundaryTurnCap11 : ℝ))) :=
    lt_min hδ hmargin
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hεδ : ε < δ := by
    have hle := min_le_left δ
      (arc.lo - (arc.anchor - (boundaryTurnCap11 : ℝ)))
    dsimp [ε]
    linarith
  have hεmargin : ε < arc.lo -
      (arc.anchor - (boundaryTurnCap11 : ℝ)) := by
    have hle := min_le_right δ
      (arc.lo - (arc.anchor - (boundaryTurnCap11 : ℝ)))
    dsimp [ε]
    linarith
  let u := arc.lo - ε
  have hul : u < arc.lo := by dsimp [u]; linarith
  have hnotInterval : ∀ x, x ∈ Set.Icc u arc.lo →
      Geometry.UnitDiskVoronoi.boundaryPoint x ∉
        Geometry.UnitDiskVoronoi.boundaryTiePoints centers := by
    intro x hx
    have habs : |x - arc.lo| < δ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
      have hle : arc.lo - x ≤ ε := by
        dsimp [u] at hx
        linarith [hx.1]
      have hlt : arc.lo - x < δ := hle.trans_lt hεδ
      convert hlt using 1
      ring
    have hxball : x ∈ Metric.ball arc.lo δ := by
      simpa [Metric.mem_ball, Real.dist_eq] using habs
    exact hball hxball
  have hstartShared : VoronoiCell centers i
      (Geometry.UnitDiskVoronoi.boundaryPoint arc.lo) := by
    rw [← boundaryPoint11_eq_sharedBoundaryPoint]
    simpa [boundaryArcEndpoint11] using
      boundaryArcEndpoint11_cell arc false
  have huUnit : inUnitDisk (Geometry.UnitDiskVoronoi.boundaryPoint u) := by
    apply (unitDisk_iff _).2
    exact (Geometry.UnitDiskVoronoi.boundaryPoint_sqNorm u).le
  obtain ⟨j, hjAtU⟩ := closest_cell_exists centers
    (Geometry.UnitDiskVoronoi.boundaryPoint u) huUnit
  have hjConst :=
    Geometry.UnitDiskVoronoi.boundary_owner_constant_on_tie_free_interval
      centers hul.le j hnotInterval hjAtU
  have hjAtLo := hjConst arc.lo ⟨hul.le, le_rfl⟩
  obtain ⟨owner, howner, hownerUnique⟩ :=
    Geometry.UnitDiskVoronoi.boundary_cell_unique_off_ties centers
      (Geometry.UnitDiskVoronoi.boundaryPoint_sqNorm arc.lo) hnotShared
  have hownerI : i = owner := hownerUnique i hstartShared
  have hownerJ : j = owner := hownerUnique j hjAtLo
  have hji : j = i := hownerJ.trans hownerI.symm
  have huCellShared : VoronoiCell centers i
      (Geometry.UnitDiskVoronoi.boundaryPoint u) := by simpa [hji] using hjAtU
  have huCell : VoronoiCell centers i (boundaryPoint11 u) := by
    simpa [boundaryPoint11_eq_sharedBoundaryPoint] using huCellShared
  have huBand : u ∈ Set.Icc
      (arc.anchor - (boundaryTurnCap11 : ℝ))
      (arc.anchor + (boundaryTurnCap11 : ℝ)) := by
    constructor
    · dsimp [u]
      linarith
    · dsimp [u]
      nlinarith [hanchor.1, arc.lo_lt_hi]
  have huLift : u ∈ boundaryCellLiftedTurns11 centers i arc.anchor :=
    ⟨huBand, by simpa [boundaryCellParamSet11] using huCell⟩
  have huIcc : u ∈ Set.Icc arc.lo arc.hi := by
    rw [← arc.interval_eq]
    exact huLift
  exact (not_le_of_gt hul) huIcc.1

private theorem boundaryArcRightEndpoint11_is_tie
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    {i : Fin 11} (arc : BoundaryArcWitness11 centers i) :
    boundaryArcEndpoint11 arc true ∈
      Geometry.UnitDiskVoronoi.boundaryTiePoints centers := by
  by_contra hnot
  have hnotShared : Geometry.UnitDiskVoronoi.boundaryPoint arc.hi ∉
      Geometry.UnitDiskVoronoi.boundaryTiePoints centers := by
    simpa [boundaryArcEndpoint11, boundaryPoint11_eq_sharedBoundaryPoint] using hnot
  have hfinite := Geometry.UnitDiskVoronoi.boundaryTiePoints_finite centers hgp.1
  have hopen : IsOpen ((Geometry.UnitDiskVoronoi.boundaryTiePoints centers)ᶜ) :=
    hfinite.isClosed.isOpen_compl
  have hcontinuous : Continuous (fun u : ℝ =>
      Geometry.UnitDiskVoronoi.boundaryPoint u) := by
    fun_prop [Geometry.UnitDiskVoronoi.boundaryPoint]
  have hpre : (fun u : ℝ => Geometry.UnitDiskVoronoi.boundaryPoint u) ⁻¹'
      ((Geometry.UnitDiskVoronoi.boundaryTiePoints centers)ᶜ) ∈ 𝓝 arc.hi := by
    apply (hopen.preimage hcontinuous).mem_nhds
    exact hnotShared
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hanchor := boundaryArcWitness11_anchor_mem arc
  have hmargin : 0 <
      (arc.anchor + (boundaryTurnCap11 : ℝ)) - arc.hi := by
    nlinarith [arc.span_lt, hanchor.1]
  let ε := min δ
      ((arc.anchor + (boundaryTurnCap11 : ℝ)) - arc.hi) / 2
  have hminpos : 0 < min δ
      ((arc.anchor + (boundaryTurnCap11 : ℝ)) - arc.hi) :=
    lt_min hδ hmargin
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hεδ : ε < δ := by
    have hle := min_le_left δ
      ((arc.anchor + (boundaryTurnCap11 : ℝ)) - arc.hi)
    dsimp [ε]
    linarith
  have hεmargin : ε <
      (arc.anchor + (boundaryTurnCap11 : ℝ)) - arc.hi := by
    have hle := min_le_right δ
      ((arc.anchor + (boundaryTurnCap11 : ℝ)) - arc.hi)
    dsimp [ε]
    linarith
  let u := arc.hi + ε
  have hihu : arc.hi < u := by dsimp [u]; linarith
  have hnotInterval : ∀ x, x ∈ Set.Icc arc.hi u →
      Geometry.UnitDiskVoronoi.boundaryPoint x ∉
        Geometry.UnitDiskVoronoi.boundaryTiePoints centers := by
    intro x hx
    have habs : |x - arc.hi| < δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have hle : x - arc.hi ≤ ε := by
        dsimp [u] at hx
        linarith [hx.2]
      exact hle.trans_lt hεδ
    have hxball : x ∈ Metric.ball arc.hi δ := by
      simpa [Metric.mem_ball, Real.dist_eq] using habs
    exact hball hxball
  have hstartShared : VoronoiCell centers i
      (Geometry.UnitDiskVoronoi.boundaryPoint arc.hi) := by
    rw [← boundaryPoint11_eq_sharedBoundaryPoint]
    simpa [boundaryArcEndpoint11] using
      boundaryArcEndpoint11_cell arc true
  have huCellShared :=
    Geometry.UnitDiskVoronoi.boundary_owner_constant_on_tie_free_interval
      centers hihu.le i hnotInterval hstartShared u ⟨hihu.le, le_rfl⟩
  have huCell : VoronoiCell centers i (boundaryPoint11 u) := by
    simpa [boundaryPoint11_eq_sharedBoundaryPoint] using huCellShared
  have huBand : u ∈ Set.Icc
      (arc.anchor - (boundaryTurnCap11 : ℝ))
      (arc.anchor + (boundaryTurnCap11 : ℝ)) := by
    constructor
    · dsimp [u]
      nlinarith [hanchor.2, arc.lo_lt_hi]
    · dsimp [u]
      linarith
  have huLift : u ∈ boundaryCellLiftedTurns11 centers i arc.anchor :=
    ⟨huBand, by simpa [boundaryCellParamSet11] using huCell⟩
  have huIcc : u ∈ Set.Icc arc.lo arc.hi := by
    rw [← arc.interval_eq]
    exact huLift
  exact (not_le_of_gt hihu) huIcc.2

private def boundaryEndpointEventPoint11
    {centers : Fin 11 → Point}
    (arc : ∀ i : BoundaryOwner11 centers,
      BoundaryArcWitness11 centers i.val)
    (e : BoundaryOwner11 centers × Bool) : Point :=
  boundaryArcEndpoint11 (arc e.1) e.2

private theorem boundaryEndpointEventPoint11_is_tie
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (arc : ∀ i : BoundaryOwner11 centers,
      BoundaryArcWitness11 centers i.val)
    (e : BoundaryOwner11 centers × Bool) :
    boundaryEndpointEventPoint11 arc e ∈
      Geometry.UnitDiskVoronoi.boundaryTiePoints centers := by
  rcases e with ⟨i, b⟩
  cases b with
  | false => exact boundaryArcLeftEndpoint11_is_tie hgp (arc i)
  | true => exact boundaryArcRightEndpoint11_is_tie hgp (arc i)

private theorem boundaryEndpointEvent_owner_ne_of_ne
    {centers : Fin 11 → Point}
    (arc : ∀ i : BoundaryOwner11 centers,
      BoundaryArcWitness11 centers i.val)
    {e f : BoundaryOwner11 centers × Bool}
    (hefPoint : boundaryEndpointEventPoint11 arc e =
      boundaryEndpointEventPoint11 arc f)
    (hef : e ≠ f) : e.1.val ≠ f.1.val := by
  intro howners
  have hownerEq : e.1 = f.1 := Subtype.ext howners
  rcases e with ⟨e, be⟩
  rcases f with ⟨f, bf⟩
  dsimp at hownerEq
  subst f
  cases be <;> cases bf
  · exact hef rfl
  · exact boundaryArcEndpoints11_ne (arc e) (by
      simpa [boundaryEndpointEventPoint11] using hefPoint)
  · exact boundaryArcEndpoints11_ne (arc e) (by
      simpa [boundaryEndpointEventPoint11] using hefPoint.symm)
  · exact hef rfl

private theorem boundaryEndpointEvent_fiber_card_le_two
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (arc : ∀ i : BoundaryOwner11 centers,
      BoundaryArcWitness11 centers i.val)
    (p : Point) :
    ((Finset.univ : Finset (BoundaryOwner11 centers × Bool)).filter
      (fun e => boundaryEndpointEventPoint11 arc e = p)).card ≤ 2 := by
  classical
  by_contra hnot
  have hthree : 2 < ((Finset.univ :
      Finset (BoundaryOwner11 centers × Bool)).filter
        (fun e => boundaryEndpointEventPoint11 arc e = p)).card :=
    Nat.lt_of_not_ge hnot
  obtain ⟨e, he, f, hf, g, hg, hef, heg, hfg⟩ :=
    Finset.two_lt_card.mp hthree
  have hePoint : boundaryEndpointEventPoint11 arc e = p :=
    (Finset.mem_filter.mp he).2
  have hfPoint : boundaryEndpointEventPoint11 arc f = p :=
    (Finset.mem_filter.mp hf).2
  have hgPoint : boundaryEndpointEventPoint11 arc g = p :=
    (Finset.mem_filter.mp hg).2
  have hefOwner : e.1.val ≠ f.1.val :=
    boundaryEndpointEvent_owner_ne_of_ne arc
      (hePoint.trans hfPoint.symm) hef
  have hegOwner : e.1.val ≠ g.1.val :=
    boundaryEndpointEvent_owner_ne_of_ne arc
      (hePoint.trans hgPoint.symm) heg
  have hfgOwner : f.1.val ≠ g.1.val :=
    boundaryEndpointEvent_owner_ne_of_ne arc
      (hfPoint.trans hgPoint.symm) hfg
  have heCell : VoronoiCell centers e.1.val p := by
    rw [← hePoint]
    exact boundaryArcEndpoint11_cell (arc e.1) e.2
  have hfCell : VoronoiCell centers f.1.val p := by
    rw [← hfPoint]
    exact boundaryArcEndpoint11_cell (arc f.1) f.2
  have hgCell : VoronoiCell centers g.1.val p := by
    rw [← hgPoint]
    exact boundaryArcEndpoint11_cell (arc g.1) g.2
  have hpUnit : sqNorm p = 1 := by
    rw [← hePoint]
    exact boundaryArcEndpoint11_unit (arc e.1) e.2
  have hefDist : sqDist p (centers e.1.val) =
      sqDist p (centers f.1.val) :=
    le_antisymm (heCell.2 f.1.val) (hfCell.2 e.1.val)
  have hegDist : sqDist p (centers e.1.val) =
      sqDist p (centers g.1.val) :=
    le_antisymm (heCell.2 g.1.val) (hgCell.2 e.1.val)
  exact hgp.2.2.2 e.1.val f.1.val g.1.val
    hefOwner hfgOwner hegOwner
    ⟨p, hpUnit, hefDist, hegDist⟩

private theorem boundaryCells_card_le_tiePoints11
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (arc : ∀ i : BoundaryOwner11 centers,
      BoundaryArcWitness11 centers i.val) :
    (unitBoundaryCells centers).card ≤
      (Geometry.UnitDiskVoronoi.boundaryTiePoints centers).ncard := by
  classical
  let E := BoundaryOwner11 centers × Bool
  let endpoint : E → Point := boundaryEndpointEventPoint11 arc
  let endpointSet : Finset Point := Finset.univ.image endpoint
  have hfiber : ∀ p ∈ endpointSet,
      ((Finset.univ : Finset E).filter (fun e => endpoint e = p)).card ≤ 2 := by
    intro p hp
    exact boundaryEndpointEvent_fiber_card_le_two hgp arc p
  have hsum := Finset.card_eq_sum_card_image endpoint (Finset.univ : Finset E)
  have hcount : 2 * (unitBoundaryCells centers).card ≤ 2 * endpointSet.card := by
    calc
      2 * (unitBoundaryCells centers).card =
          (Finset.univ : Finset E).card := by
            simp [E, Fintype.card_prod, Fintype.card_coe, mul_comm]
      _ = ∑ p ∈ endpointSet,
          ((Finset.univ : Finset E).filter (fun e => endpoint e = p)).card := by
            simpa [endpointSet] using hsum
      _ ≤ ∑ _p ∈ endpointSet, 2 := by
            apply Finset.sum_le_sum
            intro p hp
            exact hfiber p hp
      _ = 2 * endpointSet.card := by simp [mul_comm]
  have hboundaryLe : (unitBoundaryCells centers).card ≤ endpointSet.card := by
    omega
  have hfinite := Geometry.UnitDiskVoronoi.boundaryTiePoints_finite centers hgp.1
  have hsubset : endpointSet ⊆ hfinite.toFinset := by
    intro p hp
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
    exact hfinite.mem_toFinset.mpr
      (boundaryEndpointEventPoint11_is_tie hgp arc e)
  have hendpointLe : endpointSet.card ≤ hfinite.toFinset.card :=
    Finset.card_le_card hsubset
  calc
    (unitBoundaryCells centers).card ≤ endpointSet.card := hboundaryLe
    _ ≤ hfinite.toFinset.card := hendpointLe
    _ = (Geometry.UnitDiskVoronoi.boundaryTiePoints centers).ncard := by
      exact (Set.ncard_eq_toFinset_card _ hfinite).symm

theorem tripleCross_ne_of_GP11
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (i j k : Fin 11) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    DiskCovering.N11.Lower.Classification.RadialCapCore.cross
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers i) (centers j))
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers j)) ≠ 0 := by
  have harea := hgp.2.1 i j k hij hjk hik
  have hid : DiskCovering.N11.Lower.Classification.RadialCapCore.cross
      (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers i) (centers j))
      (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers j)) =
      -Geometry.Basic.PerturbationCurve.orientation
        (centers i) (centers j) (centers k) := by
    dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.cross, DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint,
      Geometry.Basic.PerturbationCurve.orientation,
      Geometry.Basic.cross, Geometry.Basic.vsub]
    ring
  rw [hid]
  exact neg_ne_zero.mpr harea

/-- The middle cell of a trivalent interior point has a global height
extremum.  The two support inequalities are the single global middle-site
identity; no local cone classification is used. -/
private theorem middleFace_support11
    {centers : Fin 11 → Point} (t : ℝ)
    (a b c : Fin 11) (p : Point)
    (hab : transverse t (centers a) < transverse t (centers b))
    (hbc : transverse t (centers b) < transverse t (centers c))
    (hface : VoronoiCell centers a p ∧ VoronoiCell centers b p ∧
      VoronoiCell centers c p)
    (hcross : DiskCovering.N11.Lower.Classification.RadialCapCore.cross
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers a) (centers b))
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers c) (centers b)) ≠ 0) :
    IsMaxOn (H t) {x | VoronoiCell centers b x} p ∨
      IsMinOn (H t) {x | VoronoiCell centers b x} p := by
  have hpa : sqDist p (centers b) = sqDist p (centers a) :=
    le_antisymm (hface.2.1.2 a) (hface.1.2 b)
  have hpc : sqDist p (centers b) = sqDist p (centers c) :=
    le_antisymm (hface.2.1.2 c) (hface.2.2.2 b)
  have hsigned : ∀ x, VoronoiCell centers b x →
      DiskCovering.N11.Lower.Classification.RadialCapCore.cross
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers a) (centers b))
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers c) (centers b)) *
        (H t x - H t p) ≤ 0 := by
    intro x hx
    have hxb : sqDist x (centers b) ≤ sqDist x (centers a) := hx.2 a
    have hxc : sqDist x (centers b) ≤ sqDist x (centers c) := hx.2 c
    exact Frontier.FrontierSupport11.middle_support t
      (centers a) (centers b) (centers c) p x hab hbc hpa hpc hxb hxc
  rcases Frontier.FrontierSupport11.signed_support_alternative
      {x : Point | VoronoiCell centers b x} (H t) p
      (DiskCovering.N11.Lower.Classification.RadialCapCore.cross
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers a) (centers b))
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers c) (centers b)))
      hcross hsigned with hmax | hmin
  · exact Or.inl hmax
  · exact Or.inr hmin

/-- Sort a geometric triple by the chosen transverse coordinate.  Its middle
site owns a globally supported height extremum. -/
private theorem tripleFace_supported11
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (t : ℝ) (i j k : Fin 11) (p : Point)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hijT : Frontier.FrontierSupport11.transverse t (centers i) ≠
      Frontier.FrontierSupport11.transverse t (centers j))
    (hjkT : Frontier.FrontierSupport11.transverse t (centers j) ≠
      Frontier.FrontierSupport11.transverse t (centers k))
    (hikT : Frontier.FrontierSupport11.transverse t (centers i) ≠
      Frontier.FrontierSupport11.transverse t (centers k))
    (hface : VoronoiCell centers i p ∧ VoronoiCell centers j p ∧
      VoronoiCell centers k p) :
    ∃ owner, (owner = i ∨ owner = j ∨ owner = k) ∧
      (IsMaxOn (H t) {x | VoronoiCell centers owner x} p ∨
        IsMinOn (H t) {x | VoronoiCell centers owner x} p) := by
  let zi := Frontier.FrontierSupport11.transverse t (centers i)
  let zj := Frontier.FrontierSupport11.transverse t (centers j)
  let zk := Frontier.FrontierSupport11.transverse t (centers k)
  rcases lt_or_gt_of_ne (by simpa [zi, zj] using hijT) with hijLt | hjiLt
  · rcases lt_or_gt_of_ne (by simpa [zj, zk] using hjkT) with hjkLt | hkjLt
    · have hs := middleFace_support11 t i j k p hijLt hjkLt hface
        (tripleCross_ne_of_GP11 hgp i j k hij hjk hik)
      exact ⟨j, Or.inr (Or.inl rfl), hs⟩
    · rcases lt_or_gt_of_ne (by simpa [zi, zk] using hikT) with hikLt | hkiLt
      · have horder1 : zi < zk := hikLt
        have horder2 : zk < zj := hkjLt
        have hs := middleFace_support11 t i k j p horder1 horder2
          ⟨hface.1, hface.2.2, hface.2.1⟩
          (tripleCross_ne_of_GP11 hgp i k j hik hjk.symm hij)
        exact ⟨k, Or.inr (Or.inr rfl), hs⟩
      · have horder1 : zk < zi := hkiLt
        have horder2 : zi < zj := hijLt
        have hs := middleFace_support11 t k i j p horder1 horder2
          ⟨hface.2.2, hface.1, hface.2.1⟩
          (tripleCross_ne_of_GP11 hgp k i j hik.symm hij hjk.symm)
        exact ⟨i, Or.inl rfl, hs⟩
  · rcases lt_or_gt_of_ne (by simpa [zi, zk] using hikT) with hikLt | hkiLt
    · have horder1 : zj < zi := hjiLt
      have horder2 : zi < zk := hikLt
      have hs := middleFace_support11 t j i k p horder1 horder2
        ⟨hface.2.1, hface.1, hface.2.2⟩
        (tripleCross_ne_of_GP11 hgp j i k hij.symm hik hjk)
      exact ⟨i, Or.inl rfl, hs⟩
    · rcases lt_or_gt_of_ne (by simpa [zj, zk] using hjkT) with hjkLt | hkjLt
      · have horder1 : zj < zk := hjkLt
        have horder2 : zk < zi := hkiLt
        have hs := middleFace_support11 t j k i p horder1 horder2
          ⟨hface.2.1, hface.2.2, hface.1⟩
          (tripleCross_ne_of_GP11 hgp j k i hjk hik.symm hij.symm)
        exact ⟨k, Or.inr (Or.inr rfl), hs⟩
      · have horder1 : zk < zj := hkjLt
        have horder2 : zj < zi := hjiLt
        have hs := middleFace_support11 t k j i p horder1 horder2
          ⟨hface.2.2, hface.2.1, hface.1⟩
          (tripleCross_ne_of_GP11 hgp k j i hjk.symm hij.symm hik.symm)
        exact ⟨j, Or.inr (Or.inl rfl), hs⟩

/-- A finite family of nonzero vectors admits one transverse coordinate that
is nonzero on every vector. -/
private theorem exists_slope_avoiding_transverse11
    (directions : Finset Point)
    (hnonzero : ∀ v ∈ directions, v ≠ (0, 0)) :
    ∃ t : ℝ, ∀ v ∈ directions,
      Frontier.FrontierSupport11.transverse t v ≠ 0 := by
  classical
  let bad : Finset ℝ :=
    (directions.filter fun v : Point => v.1 ≠ 0).image
      (fun v : Point => v.2 / v.1)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, ?_⟩
  intro v hv hz
  by_cases hx : v.1 = 0
  · have hy : v.2 = 0 := by
      dsimp [Frontier.FrontierSupport11.transverse] at hz
      rw [hx] at hz
      simpa using hz
    exact hnonzero v hv (Prod.ext hx hy)
  · have hratio : t = v.2 / v.1 := by
      apply (eq_div_iff hx).mpr
      dsimp [Frontier.FrontierSupport11.transverse] at hz
      linarith
    apply ht
    rw [hratio]
    exact Finset.mem_image.mpr ⟨v,
      Finset.mem_filter.mpr ⟨hv, hx⟩, rfl⟩

/-- Choose the single generic height after the real boundary switches are
known.  It avoids all center bisectors and every switch point, so the same
height supports triple faces and boundary events without collisions at the
two extrema of the unit disk. -/
theorem exists_diagram_height11
    {centers : Fin 11 → Point} {B : ℕ}
    (hgp : GeneralPosition11 centers)
    (anchors : Fin B → Point)
    (hanchor : ∀ b, sqNorm (anchors b) = 1) :
    ∃ t : ℝ,
      (∀ i j, i ≠ j →
        Frontier.FrontierSupport11.transverse t (centers i) ≠
          Frontier.FrontierSupport11.transverse t (centers j)) ∧
      (∀ b, Frontier.FrontierSupport11.transverse t (anchors b) ≠ 0) := by
  classical
  let centerPairs : Finset (Fin 11 × Fin 11) :=
    (Finset.univ : Finset (Fin 11 × Fin 11)).filter fun e => e.1 ≠ e.2
  let centerDirections : Finset Point := centerPairs.image fun e =>
    DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers e.1) (centers e.2)
  let anchorDirections : Finset Point := Finset.univ.image anchors
  let directions := centerDirections ∪ anchorDirections
  have hnonzero : ∀ v ∈ directions, v ≠ (0, 0) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hc | hb
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc
      have he' := (Finset.mem_filter.mp he).2
      have hcenters : centers e.1 ≠ centers e.2 := by
        intro heq
        exact he' (hgp.1 heq)
      intro hz
      have hzero : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist (centers e.1) (centers e.2) = 0 := by
        rw [← DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm_subPoint]
        rw [hz]
        simp [DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm]
      exact hcenters ((DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist_eq_zero_iff _ _).mp hzero)
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
      intro hz
      have hz' : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm (anchors b) = 0 := by
        rw [hz]
        simp [DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm]
      have hu := hanchor b
      change DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm (anchors b) = 1 at hu
      linarith
  obtain ⟨t, ht⟩ := exists_slope_avoiding_transverse11 directions hnonzero
  refine ⟨t, ?_, ?_⟩
  · intro i j hij
    have hmem : DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers i) (centers j) ∈ directions :=
      Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩))
    have h := ht _ hmem
    have hid : Frontier.FrontierSupport11.transverse t
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers i) (centers j)) =
        Frontier.FrontierSupport11.transverse t (centers i) -
          Frontier.FrontierSupport11.transverse t (centers j) := by
      dsimp [Frontier.FrontierSupport11.transverse,
        DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint]
      ring
    have hdiff : Frontier.FrontierSupport11.transverse t (centers i) -
        Frontier.FrontierSupport11.transverse t (centers j) ≠ 0 := by
      intro hzero
      apply h
      rw [hid]
      exact hzero
    intro hEq
    exact hdiff (sub_eq_zero.mpr hEq)
  · intro b
    have hmem : anchors b ∈ directions :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨b, Finset.mem_univ _, rfl⟩))
    exact ht _ hmem

/-- A real boundary switch also supports a global extremum on one of its
two owner cells.  The circular support identity uses the tangent to the
unit circle and the pair bisector; both multipliers are nonzero by the
generic-height choice and the strict secant inequality. -/
private theorem boundarySwitch_supported11
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (t : ℝ) (i j : Fin 11) (hij : i ≠ j) (p : Point)
    (hp : sqNorm p = 1)
    (hpi : VoronoiCell centers i p) (hpj : VoronoiCell centers j p)
    (hwall : ∀ k, sqNorm (centers k) < 1)
    (hpairHeight : Frontier.FrontierSupport11.transverse t (centers i) ≠
      Frontier.FrontierSupport11.transverse t (centers j))
    (hpointHeight : Frontier.FrontierSupport11.transverse t p ≠ 0) :
    ∃ owner, (owner = i ∨ owner = j) ∧
      (IsMaxOn (H t) {x | VoronoiCell centers owner x} p ∨
        IsMinOn (H t) {x | VoronoiCell centers owner x} p) := by
  let n : DiskCovering.N11.Lower.Classification.RadialCapCore.Point :=
    DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i)
  let sideCoeff := Frontier.FrontierSupport11.switchS t n *
    Frontier.FrontierSupport11.switchK t p
  let coeff := Frontier.FrontierSupport11.switchS t n *
    DiskCovering.N11.Lower.Classification.RadialCapCore.cross p n
  have hcenters : centers i ≠ centers j := by
    intro heq
    exact hij (hgp.1 heq)
  have hiwall : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm (centers i) < 1 := by
    change sqNorm (centers i) < 1 at *
    exact hwall i
  have hjwall : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm (centers j) < 1 := by
    change sqNorm (centers j) < 1 at *
    exact hwall j
  have htie : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers i) =
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers j) :=
    le_antisymm (hpi.2 j) (hpj.2 i)
  have hbisector := (DiskCovering.N11.Lower.Classification.RadialCapCore.equidistance_iff_bisector
    p (centers i) (centers j)).mp htie
  have hsecat := DiskCovering.N11.Lower.Classification.RadialCapCore.bisector_strict_secant
    (centers i) (centers j) hiwall hjwall hcenters
  have hnsq : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm n =
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist (centers i) (centers j) := by
    dsimp [n, DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist,
      DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint]
    ring
  have hdot : DiskCovering.N11.Lower.Classification.RadialCapCore.dot n p ^ 2 <
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm n := by
    have hbis : 2 * DiskCovering.N11.Lower.Classification.RadialCapCore.dot n p =
        DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm (centers j) -
          DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm (centers i) := by simpa [n] using hbisector
    rw [hnsq]
    nlinarith [hsecat, hbis]
  have horth : DiskCovering.N11.Lower.Classification.RadialCapCore.dot p n ^ 2 +
      DiskCovering.N11.Lower.Classification.RadialCapCore.cross p n ^ 2 =
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm p * DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm n := by
    dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.dot, DiskCovering.N11.Lower.Classification.RadialCapCore.cross,
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm]
    ring
  have hpDot : DiskCovering.N11.Lower.Classification.RadialCapCore.dot p n = DiskCovering.N11.Lower.Classification.RadialCapCore.dot n p := by
    dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.dot]
    ring
  have hcross : DiskCovering.N11.Lower.Classification.RadialCapCore.cross p n ≠ 0 := by
    intro hzero
    have hpCore : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm p = 1 := hp
    rw [hpCore, hpDot, hzero] at horth
    nlinarith [hdot]
  have hswitchS : Frontier.FrontierSupport11.switchS t n ≠ 0 := by
    have hid : Frontier.FrontierSupport11.switchS t n =
        Frontier.FrontierSupport11.transverse t (centers j) -
          Frontier.FrontierSupport11.transverse t (centers i) := by
      dsimp [Frontier.FrontierSupport11.switchS, Frontier.FrontierSupport11.transverse,
        n, DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint]
      ring
    intro hz
    apply hpairHeight
    rw [hid] at hz
    exact (sub_eq_zero.mp hz).symm
  have hswitchK : Frontier.FrontierSupport11.switchK t p ≠ 0 := by
    have hid : Frontier.FrontierSupport11.switchK t p =
        -Frontier.FrontierSupport11.transverse t p := by
      dsimp [Frontier.FrontierSupport11.switchK, Frontier.FrontierSupport11.transverse]
      ring
    intro hz
    apply hpointHeight
    rw [hid] at hz
    exact neg_eq_zero.mp hz
  have hcoeff : coeff ≠ 0 := by
    dsimp [coeff]
    exact mul_ne_zero hswitchS hcross
  have hsideCoeff : sideCoeff ≠ 0 := by
    dsimp [sideCoeff]
    exact mul_ne_zero hswitchS hswitchK
  have hsideI (hpositive : 0 ≤ sideCoeff) :
      ∀ x, VoronoiCell centers i x →
        sideCoeff * DiskCovering.N11.Lower.Classification.RadialCapCore.dot n
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint x p) ≤ 0 := by
    intro x hx
    have hcomp := Frontier.FrontierSupport11.comparison_support
      (centers j) (centers i) p x htie (hx.2 j)
    exact mul_nonpos_of_nonneg_of_nonpos hpositive hcomp
  have hsideJ (hnegative : sideCoeff ≤ 0) :
      ∀ x, VoronoiCell centers j x →
        sideCoeff * DiskCovering.N11.Lower.Classification.RadialCapCore.dot n
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint x p) ≤ 0 := by
    intro x hx
    have hcomp := Frontier.FrontierSupport11.comparison_support
      (centers i) (centers j) p x htie.symm (hx.2 i)
    have hdot : 0 ≤ DiskCovering.N11.Lower.Classification.RadialCapCore.dot n
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint x p) := by
      have hid : DiskCovering.N11.Lower.Classification.RadialCapCore.dot n
          (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint x p) =
          -DiskCovering.N11.Lower.Classification.RadialCapCore.dot
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers i) (centers j))
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint x p) := by
        dsimp [n, DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint,
          DiskCovering.N11.Lower.Classification.RadialCapCore.dot]
        ring
      rw [hid]
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hnegative hdot
  by_cases hpositive : 0 < sideCoeff
  · have hglobal : ∀ x ∈ {x : Point | VoronoiCell centers i x},
        coeff * (H t x - H t p) ≤ 0 := by
      intro x hx
      have hside := hsideI hpositive.le x hx
      have hcoverPoint : inUnitDisk x := hx.1
      have hunitx : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm x ≤ 1 := by
        exact (unitDisk_iff x).mp hcoverPoint
      have hsigned := Frontier.FrontierSupport11.switch_support t p n x hp hunitx hside
      simpa [coeff] using hsigned
    rcases Frontier.FrontierSupport11.signed_support_alternative
        {x : Point | VoronoiCell centers i x} (H t) p coeff hcoeff hglobal with
      hmax | hmin
    · exact ⟨i, Or.inl rfl, Or.inl hmax⟩
    · exact ⟨i, Or.inl rfl, Or.inr hmin⟩
  · have hnegative : sideCoeff < 0 := lt_of_le_of_ne
      (le_of_not_gt hpositive) hsideCoeff
    have hglobal : ∀ x ∈ {x : Point | VoronoiCell centers j x},
        coeff * (H t x - H t p) ≤ 0 := by
      intro x hx
      have hside := hsideJ hnegative.le x hx
      have hcoverPoint : inUnitDisk x := hx.1
      have hunitx : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm x ≤ 1 :=
        (unitDisk_iff x).mp hcoverPoint
      have hsigned := Frontier.FrontierSupport11.switch_support t p n x hp hunitx hside
      simpa [coeff] using hsigned
    rcases Frontier.FrontierSupport11.signed_support_alternative
        {x : Point | VoronoiCell centers j x} (H t) p coeff hcoeff hglobal with
      hmax | hmin
    · exact ⟨j, Or.inr rfl, Or.inl hmax⟩
    · exact ⟨j, Or.inr rfl, Or.inr hmin⟩

private def affineRay11 (p d : Point) (s : ℝ) : Point :=
  DiskCovering.N11.Lower.Classification.RadialCapCore.addPoint p (DiskCovering.N11.Lower.Classification.RadialCapCore.scale s d)

private theorem coreDot_comm11 (p q : Point) :
    DiskCovering.N11.Lower.Classification.RadialCapCore.dot p q = DiskCovering.N11.Lower.Classification.RadialCapCore.dot q p := by
  dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.dot]
  ring

private theorem affineRay_continuous11 (p d : Point) :
    Continuous (fun s : ℝ => affineRay11 p d s) := by
  fun_prop [affineRay11, DiskCovering.N11.Lower.Classification.RadialCapCore.addPoint,
    DiskCovering.N11.Lower.Classification.RadialCapCore.scale]

private theorem distanceDifference_affineRay11
    (a b p d : Point) (s : ℝ) :
    DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist (affineRay11 p d s) a -
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist (affineRay11 p d s) b =
    (DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p a - DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p b) +
      2 * s * DiskCovering.N11.Lower.Classification.RadialCapCore.dot
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint b a) d := by
  dsimp [affineRay11, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist,
    DiskCovering.N11.Lower.Classification.RadialCapCore.addPoint, DiskCovering.N11.Lower.Classification.RadialCapCore.scale,
    DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint, DiskCovering.N11.Lower.Classification.RadialCapCore.dot]
  ring

private def strictRayRegion11 (centers : Fin 11 → Point)
    (i : Fin 11) (excluded : Finset (Fin 11)) : Set Point :=
  {x | DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm x < 1} ∩
    ⋂ l : Fin 11, {x | l ∈ excluded ∨
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist x (centers i) <
        DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist x (centers l)}

private theorem strictRayRegion_open11
    (centers : Fin 11 → Point) (i : Fin 11)
    (excluded : Finset (Fin 11)) :
    IsOpen (strictRayRegion11 centers i excluded) := by
  have hnorm : Continuous (fun x : Point => DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm x) := by
    fun_prop [DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm]
  have hdist (l : Fin 11) :
      Continuous (fun x : Point => DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist x (centers l)) := by
    fun_prop [DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist]
  unfold strictRayRegion11
  apply (isOpen_Iio.preimage hnorm).inter
  apply isOpen_iInter_of_finite
  intro l
  by_cases hl : l ∈ excluded
  · simp [hl]
  · simpa [hl] using isOpen_lt (hdist i) (hdist l)

private theorem affineRay_enters_open11
    (U : Set Point) (hopen : IsOpen U) (p d : Point) (hp : p ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, |s| < δ → affineRay11 p d s ∈ U := by
  let q : ℝ → Point := fun s => affineRay11 p d s
  have hcont : Continuous q := by
    change Continuous (fun s : ℝ => affineRay11 p d s)
    exact affineRay_continuous11 p d
  have hzero : q 0 = p := by simp [q, affineRay11, DiskCovering.N11.Lower.Classification.RadialCapCore.addPoint,
    DiskCovering.N11.Lower.Classification.RadialCapCore.scale]
  have hpre : q ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    have hqopen : IsOpen (q ⁻¹' U) := hopen.preimage hcont
    apply hqopen.mem_nhds
    change q 0 ∈ U
    rw [hzero]
    exact hp
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨δ, hδ, ?_⟩
  intro s hs
  have hmem : s ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball, Real.dist_eq] using hs
  exact hball hmem

/- A shared pair of Voronoi cells lies on one line.  Moving from a triple
vertex in an outward normal direction therefore reaches, at a finite
endpoint, either the clipping circle or another triple vertex. -/
theorem outwardSharedEndpoint11
    {centers : Fin 11 → Point} {i j k : Fin 11}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hgp : GeneralPosition11 centers) (p d : Point)
    (hface : VoronoiCell centers i p ∧ VoronoiCell centers j p ∧
      VoronoiCell centers k p)
    (hd : d ≠ (0, 0))
    (hperp : DiskCovering.N11.Lower.Classification.RadialCapCore.dot
      (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i)) d = 0)
    (hthird : DiskCovering.N11.Lower.Classification.RadialCapCore.dot d
      (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers i)) < 0) :
    ∃ q, q ∈ sharedPairCellSet centers i j ∧
      DiskCovering.N11.Lower.Classification.RadialCapCore.dot d p < DiskCovering.N11.Lower.Classification.RadialCapCore.dot d q ∧
      (sqNorm q = 1 ∨ ∃ l, l ≠ i ∧ l ≠ j ∧
        VoronoiCell centers l q) := by
  classical
  have htieIJ : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers i) =
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers j) :=
    le_antisymm (hface.1.2 j) (hface.2.1.2 i)
  have htieIK : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers i) =
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers k) :=
    le_antisymm (hface.1.2 k) (hface.2.2.2 i)
  have hpdisk : 0 ≤ DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm p ∧
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm p ≤ 1 := by
    have h := (unitDisk_iff p).mp hface.1.1
    have hcore : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm p ≤ 1 := by
      simpa [Geometry.Basic.sqNorm, DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm] using h
    exact ⟨DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm_nonneg p, hcore⟩
  have hpBoundaryFalse : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm p ≠ 1 := by
    intro hp1
    have hbc : Geometry.Basic.BoundaryCircumcenter
        (centers i) (centers j) (centers k) :=
      ⟨p, by simpa [Geometry.Basic.sqNorm, DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm] using hp1,
        htieIJ, htieIK⟩
    exact hgp.2.2.2 i j k hij hjk hik hbc
  have hpinside : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm p < 1 :=
    lt_of_le_of_ne hpdisk.2 hpBoundaryFalse
  have hstrictOutside : ∀ l, l ≠ i → l ≠ j → l ≠ k →
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers i) <
        DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers l) ∧
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers j) <
        DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers l) := by
    intro l hli hlj hlk
    have hneI : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers i) ≠
        DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers l) := by
      intro heq
      have hfour : Geometry.Basic.FourPointCocircular
          (centers i) (centers j) (centers k) (centers l) :=
        ⟨p, htieIJ, htieIK, heq⟩
      exact hgp.2.2.1 i j k l hij hik hli.symm hjk hlj.symm hlk.symm hfour
    have hI := lt_of_le_of_ne (hface.1.2 l) hneI
    have hneJ : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers j) ≠
        DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers l) := by
      intro heq
      exact hneI (htieIJ.trans heq)
    have hJ := lt_of_le_of_ne (hface.2.1.2 l) hneJ
    exact ⟨hI, hJ⟩
  let tri : Finset (Fin 11) := {i, j, k}
  let U := strictRayRegion11 centers i tri
  have hpU : p ∈ U := by
    refine ⟨hpinside, Set.mem_iInter.mpr ?_⟩
    intro l
    by_cases hli : l = i
    · exact Or.inl (by simp [tri, hli])
    · by_cases hlj : l = j
      · exact Or.inl (by simp [tri, hlj])
      · by_cases hlk : l = k
        · exact Or.inl (by simp [tri, hlk])
        · exact Or.inr (hstrictOutside l hli hlj hlk).1
  have hUopen := strictRayRegion_open11 centers i tri
  obtain ⟨δ, hδ, hnear⟩ := affineRay_enters_open11 U hUopen p d hpU
  let τ := δ / 2
  have hτ : 0 < τ ∧ |τ| < δ := by
    dsimp [τ]
    rw [abs_of_pos (by linarith : 0 < δ / 2)]
    constructor <;> linarith
  let q0 := affineRay11 p d τ
  have hq0U := hnear τ hτ.2
  have hq0Norm : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm q0 < 1 := hq0U.1
  have hq0Pair : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q0 (centers i) =
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q0 (centers j) := by
    have hdiff := distanceDifference_affineRay11
      (centers i) (centers j) p d τ
    rw [htieIJ, hperp] at hdiff
    have hz : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q0 (centers i) -
        DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q0 (centers j) = 0 := by
      dsimp [q0]
      nlinarith [hdiff]
    exact sub_eq_zero.mp hz
  have hq0Third : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q0 (centers i) <
      DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q0 (centers k) := by
    have hdiff := distanceDifference_affineRay11
      (centers i) (centers k) p d τ
    have hbase : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers i) -
        DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist p (centers k) = 0 :=
      sub_eq_zero.mpr htieIK
    have hthird' : DiskCovering.N11.Lower.Classification.RadialCapCore.dot
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers i)) d < 0 := by
      calc
        _ = DiskCovering.N11.Lower.Classification.RadialCapCore.dot d
            (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers i)) :=
          coreDot_comm11 _ _
        _ < 0 := hthird
    have hmove : 2 * τ * DiskCovering.N11.Lower.Classification.RadialCapCore.dot
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers k) (centers i)) d < 0 := by
      nlinarith [mul_neg_of_pos_of_neg hτ.1 hthird']
    rw [hbase] at hdiff
    have hdiffNeg : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist (affineRay11 p d τ)
        (centers i) - DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist (affineRay11 p d τ)
        (centers k) < 0 := by
      rw [hdiff]
      simpa using hmove
    have hleft := sub_lt_zero.mp hdiffNeg
    simpa [q0] using hleft
  have hq0A : VoronoiCell centers i q0 := by
    refine ⟨?_, ?_⟩
    · apply (unitDisk_iff q0).2
      simpa [Geometry.Basic.sqNorm, DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm] using hq0Norm.le
    · intro l
      by_cases hli : l = i
      · simp [hli]
      · by_cases hlj : l = j
        · rw [hlj]
          simpa [DiskCovering.sqDist, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] using hq0Pair.le
        · by_cases hlk : l = k
          · rw [hlk]
            simpa [DiskCovering.sqDist, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] using hq0Third.le
          · have hnot : l ∉ tri := by simp [tri, hli, hlj, hlk]
            have hstrict := (Set.mem_iInter.mp hq0U.2 l)
            rcases hstrict with hin | hlt
            · exact (hnot hin).elim
            · simpa [DiskCovering.sqDist, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] using hlt.le
  have hq0B : VoronoiCell centers j q0 := by
    refine ⟨hq0A.1, ?_⟩
    intro l
    by_cases hlj : l = j
    · simp [hlj]
    · by_cases hli : l = i
      · rw [hli]
        simpa [DiskCovering.sqDist, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] using hq0Pair.symm.le
      · by_cases hlk : l = k
        · rw [hlk]
          have hle : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q0 (centers j) ≤
              DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q0 (centers k) :=
            hq0Pair.symm.le.trans hq0Third.le
          simpa [DiskCovering.sqDist, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] using hle
        · have hstrict := (Set.mem_iInter.mp hq0U.2 l)
          rcases hstrict with hin | hlt
          · have hnot : l ∉ tri := by simp [tri, hli, hlj, hlk]
            exact (hnot hin).elim
          · have hle : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q0 (centers j) ≤
                DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q0 (centers l) :=
              hq0Pair.symm.le.trans hlt.le
            simpa [DiskCovering.sqDist, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] using hle
  have hpShared : p ∈ sharedPairCellSet centers i j := ⟨hface.1, hface.2.1⟩
  have hq0Shared : q0 ∈ sharedPairCellSet centers i j := ⟨hq0A, hq0B⟩
  have hnormd : 0 < DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm d := by
    have hcoord : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (Prod.ext h.1 h.2)
    rcases hcoord with hdx | hdy
    · have hsq : 0 < d.1 ^ 2 := sq_pos_of_ne_zero hdx
      dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm]
      nlinarith [sq_nonneg d.2]
    · have hsq : 0 < d.2 ^ 2 := sq_pos_of_ne_zero hdy
      dsimp [DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm]
      nlinarith [sq_nonneg d.1]
  have hdotq0 : DiskCovering.N11.Lower.Classification.RadialCapCore.dot d p <
      DiskCovering.N11.Lower.Classification.RadialCapCore.dot d q0 := by
    have hlin : DiskCovering.N11.Lower.Classification.RadialCapCore.dot d q0 - DiskCovering.N11.Lower.Classification.RadialCapCore.dot d p =
        τ * DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm d := by
      dsimp [q0, τ, affineRay11, DiskCovering.N11.Lower.Classification.RadialCapCore.addPoint,
        DiskCovering.N11.Lower.Classification.RadialCapCore.scale, DiskCovering.N11.Lower.Classification.RadialCapCore.dot,
        DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm]
      ring
    nlinarith [hlin, mul_pos hτ.1 hnormd]
  have hsharedNonempty : (sharedPairCellSet centers i j).Nonempty :=
    ⟨q0, hq0Shared⟩
  have hscoreCont : Continuous (fun x : Point =>
      DiskCovering.N11.Lower.Classification.RadialCapCore.dot d x) := by
    fun_prop [DiskCovering.N11.Lower.Classification.RadialCapCore.dot]
  obtain ⟨q, hqmem, hqMax⟩ :=
    (sharedPairCellSet_isCompact centers i j).exists_isMaxOn
      hsharedNonempty hscoreCont.continuousOn
  have hpq : DiskCovering.N11.Lower.Classification.RadialCapCore.dot d p < DiskCovering.N11.Lower.Classification.RadialCapCore.dot d q := by
    exact hdotq0.trans_le (hqMax hq0Shared)
  rcases hqmem with ⟨hqi, hqj⟩
  have hqnorm : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm q ≤ 1 :=
    (unitDisk_iff q).mp hqi.1
  by_cases hqBoundary : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm q = 1
  · exact ⟨q, ⟨hqi, hqj⟩, hpq, Or.inl (by
      simpa [Geometry.Basic.sqNorm, DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm] using hqBoundary)⟩
  · have hqInterior : DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm q < 1 :=
      lt_of_le_of_ne hqnorm hqBoundary
    by_cases hqHasThird : ∃ l, l ≠ i ∧ l ≠ j ∧ VoronoiCell centers l q
    · exact ⟨q, ⟨hqi, hqj⟩, hpq, Or.inr hqHasThird⟩
    · have hstrictMax : ∀ l, l ≠ i → l ≠ j →
          DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q (centers i) <
            DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q (centers l) := by
        intro l hli hlj
        have hleCore : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q (centers i) ≤
            DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q (centers l) := by
          simpa [DiskCovering.sqDist, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] using hqi.2 l
        by_contra hnot
        have heq : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q (centers i) =
            DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q (centers l) :=
          le_antisymm hleCore (le_of_not_gt hnot)
        have hlcell : VoronoiCell centers l q := by
          refine ⟨hqi.1, ?_⟩
          intro m
          have heqD : sqDist q (centers i) = sqDist q (centers l) := by
            simpa [DiskCovering.sqDist, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] using heq
          calc
            sqDist q (centers l) = sqDist q (centers i) := heqD.symm
            _ ≤ sqDist q (centers m) := hqi.2 m
        exact hqHasThird ⟨l, hli, hlj, hlcell⟩
      let pair : Finset (Fin 11) := {i, j}
      let Umax := strictRayRegion11 centers i pair
      have hqUmax : q ∈ Umax := by
        refine ⟨hqInterior, Set.mem_iInter.mpr ?_⟩
        intro l
        by_cases hli : l = i
        · exact Or.inl (by simp [pair, hli])
        · by_cases hlj : l = j
          · exact Or.inl (by simp [pair, hlj])
          · exact Or.inr (by
              simpa [DiskCovering.sqDist, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] using
                hstrictMax l hli hlj)
      have hUmaxOpen := strictRayRegion_open11 centers i pair
      obtain ⟨δmax, hδmax, hnearmax⟩ :=
        affineRay_enters_open11 Umax hUmaxOpen q d hqUmax
      let s := δmax / 2
      have hs : 0 < s ∧ |s| < δmax := by
        dsimp [s]
        rw [abs_of_pos (by linarith : 0 < δmax / 2)]
        constructor <;> linarith
      let q' := affineRay11 q d s
      have hq'U := hnearmax s hs.2
      have hpairMax : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q (centers i) =
          DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q (centers j) := by
        have hpairD : sqDist q (centers i) = sqDist q (centers j) :=
          le_antisymm (hqi.2 j) (hqj.2 i)
        simpa [DiskCovering.sqDist, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] using hpairD
      have hq'Pair : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q' (centers i) =
          DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q' (centers j) := by
        have hdiff := distanceDifference_affineRay11
          (centers i) (centers j) q d s
        rw [sub_eq_zero.mpr hpairMax, hperp] at hdiff
        have hz : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q' (centers i) -
            DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q' (centers j) = 0 := by
          simpa [q'] using hdiff
        exact sub_eq_zero.mp hz
      have hq'CellI : VoronoiCell centers i q' := by
        refine ⟨?_, ?_⟩
        · apply (unitDisk_iff q').2
          simpa [Geometry.Basic.sqNorm, DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm] using hq'U.1.le
        · intro l
          by_cases hli : l = i
          · simp [hli]
          · by_cases hlj : l = j
            · rw [hlj]
              simpa [DiskCovering.sqDist, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] using hq'Pair.le
            · have hmem := (Set.mem_iInter.mp hq'U.2 l)
              rcases hmem with hmem | hlt
              · have hnot : l ∉ pair := by simp [pair, hli, hlj]
                exact (hnot hmem).elim
              · simpa [DiskCovering.sqDist, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] using hlt.le
      have hq'CellJ : VoronoiCell centers j q' := by
        refine ⟨hq'CellI.1, ?_⟩
        intro l
        by_cases hlj : l = j
        · simp [hlj]
        · by_cases hli : l = i
          · rw [hli]
            simpa [DiskCovering.sqDist, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] using hq'Pair.symm.le
          · have hmem := (Set.mem_iInter.mp hq'U.2 l)
            rcases hmem with hmem | hlt
            · have hnot : l ∉ pair := by simp [pair, hli, hlj]
              exact (hnot hmem).elim
            · have hle : DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q' (centers j) ≤
                  DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist q' (centers l) :=
                hq'Pair.symm.le.trans hlt.le
              simpa [DiskCovering.sqDist, DiskCovering.N11.Lower.Classification.RadialCapCore.sqDist] using hle
      have hq'Shared : q' ∈ sharedPairCellSet centers i j := ⟨hq'CellI, hq'CellJ⟩
      have hdotq' : DiskCovering.N11.Lower.Classification.RadialCapCore.dot d q <
          DiskCovering.N11.Lower.Classification.RadialCapCore.dot d q' := by
        have hlin : DiskCovering.N11.Lower.Classification.RadialCapCore.dot d q' -
            DiskCovering.N11.Lower.Classification.RadialCapCore.dot d q = s * DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm d := by
          dsimp [q', affineRay11, DiskCovering.N11.Lower.Classification.RadialCapCore.addPoint,
            DiskCovering.N11.Lower.Classification.RadialCapCore.scale, DiskCovering.N11.Lower.Classification.RadialCapCore.dot,
            DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm]
          ring
        nlinarith [hlin, mul_pos hs.1 hnormd]
      exact False.elim ((not_le_of_gt hdotq') (hqMax hq'Shared))

private theorem cellSupportedExtremum_unique11
    {centers : Fin 11 → Point} (t : ℝ)
    (hgeneric : ∀ i j, i ≠ j →
      Frontier.FrontierSupport11.transverse t (centers i) ≠
        Frontier.FrontierSupport11.transverse t (centers j))
    (i : Fin 11) (isMax : Bool) {A B : Point}
    (hA : VoronoiCell centers i A) (hB : VoronoiCell centers i B)
    (hAext : if isMax then
        IsMaxOn (H t) {x | VoronoiCell centers i x} A
      else IsMinOn (H t) {x | VoronoiCell centers i x} A)
    (hBext : if isMax then
        IsMaxOn (H t) {x | VoronoiCell centers i x} B
      else IsMinOn (H t) {x | VoronoiCell centers i x} B) :
    A = B := by
  let u : Point := (1, t)
  have hu : 0 < DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm u := by
    dsimp [u, DiskCovering.N11.Lower.Classification.RadialCapCore.sqNorm]
    nlinarith [sq_nonneg t]
  have hcross : ∀ j, j ≠ i →
      DiskCovering.N11.Lower.Classification.RadialCapCore.cross u
        (DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint (centers j) (centers i)) ≠ 0 := by
    intro j hji hzero
    apply hgeneric i j hji.symm
    dsimp [u, DiskCovering.N11.Lower.Classification.RadialCapCore.cross, DiskCovering.N11.Lower.Classification.RadialCapCore.subPoint,
      Frontier.FrontierSupport11.transverse] at hzero ⊢
    linarith
  have hAcore : DiskCovering.N11.Lower.Classification.RadialCapCore.Cell centers i A :=
    (DiskCovering.N11.Lower.Classification.RadialGPAdapter11.core_cell_iff centers i A).mpr hA
  have hBcore : DiskCovering.N11.Lower.Classification.RadialCapCore.Cell centers i B :=
    (DiskCovering.N11.Lower.Classification.RadialGPAdapter11.core_cell_iff centers i B).mpr hB
  have hHu : H t = DiskCovering.N11.Lower.Classification.RadialCapCore.dot u := by
    funext x
    dsimp [H, u, DiskCovering.N11.Lower.Classification.RadialCapCore.dot]
    ring
  cases isMax with
  | false =>
      simp at hAext hBext
      have hAmin : IsMinOn (DiskCovering.N11.Lower.Classification.RadialCapCore.dot u)
          {x | DiskCovering.N11.Lower.Classification.RadialCapCore.Cell centers i x} A := by
        rw [← hHu]
        simpa only [DiskCovering.N11.Lower.Classification.RadialGPAdapter11.core_cell_iff] using hAext
      have hBmin : IsMinOn (DiskCovering.N11.Lower.Classification.RadialCapCore.dot u)
          {x | DiskCovering.N11.Lower.Classification.RadialCapCore.Cell centers i x} B := by
        rw [← hHu]
        simpa only [DiskCovering.N11.Lower.Classification.RadialGPAdapter11.core_cell_iff] using hBext
      exact DiskCovering.N11.Lower.Classification.RadialCapCore.cell_minimizer_unique centers i u hu hcross
        hAcore hBcore hAmin hBmin
  | true =>
      simp at hAext hBext
      have hAmax : IsMaxOn (DiskCovering.N11.Lower.Classification.RadialCapCore.dot u)
          {x | DiskCovering.N11.Lower.Classification.RadialCapCore.Cell centers i x} A := by
        rw [← hHu]
        simpa only [DiskCovering.N11.Lower.Classification.RadialGPAdapter11.core_cell_iff] using hAext
      have hBmax : IsMaxOn (DiskCovering.N11.Lower.Classification.RadialCapCore.dot u)
          {x | DiskCovering.N11.Lower.Classification.RadialCapCore.Cell centers i x} B := by
        rw [← hHu]
        simpa only [DiskCovering.N11.Lower.Classification.RadialGPAdapter11.core_cell_iff] using hBext
      exact DiskCovering.N11.Lower.Classification.RadialCapCore.cell_maximizer_unique centers i u hu hcross
        hAcore hBcore hAmax hBmax

private theorem geometricFace_supportSlot_exists11
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (t : ℝ)
    (hgeneric : ∀ i j, i ≠ j →
      Frontier.FrontierSupport11.transverse t (centers i) ≠
        Frontier.FrontierSupport11.transverse t (centers j))
    (f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers) :
    ∃ slot : Fin 11 × Bool,
      slot.1 ∈ f.val ∧
      (if slot.2 then
        IsMaxOn (H t) {x | VoronoiCell centers slot.1 x} f.witness
      else IsMinOn (H t) {x | VoronoiCell centers slot.1 x} f.witness) := by
  have h01 : f.labels 0 ≠ f.labels 1 :=
    f.labels.injective.ne (by decide)
  have h12 : f.labels 1 ≠ f.labels 2 :=
    f.labels.injective.ne (by decide)
  have h02 : f.labels 0 ≠ f.labels 2 :=
    f.labels.injective.ne (by decide)
  have hface :
      VoronoiCell centers (f.labels 0) f.witness ∧
      VoronoiCell centers (f.labels 1) f.witness ∧
      VoronoiCell centers (f.labels 2) f.witness := by
    exact ⟨f.witness_mem hgp.2.1 _ (f.labels_mem 0),
      f.witness_mem hgp.2.1 _ (f.labels_mem 1),
      f.witness_mem hgp.2.1 _ (f.labels_mem 2)⟩
  obtain ⟨owner, howner, hsupported⟩ := tripleFace_supported11 hgp t
    (f.labels 0) (f.labels 1) (f.labels 2) f.witness
    h01 h12 h02 (hgeneric _ _ h01) (hgeneric _ _ h12)
    (hgeneric _ _ h02) hface
  have hmem : owner ∈ f.val := by
    rcases howner with rfl | rfl | rfl
    · exact f.labels_mem 0
    · exact f.labels_mem 1
    · exact f.labels_mem 2
  rcases hsupported with hmax | hmin
  · exact ⟨(owner, true), hmem, by simpa using hmax⟩
  · exact ⟨(owner, false), hmem, by simpa using hmin⟩

@[no_expose] noncomputable def geometricFace_supportSlot11
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (t : ℝ)
    (hgeneric : ∀ i j, i ≠ j →
      Frontier.FrontierSupport11.transverse t (centers i) ≠
        Frontier.FrontierSupport11.transverse t (centers j))
    (f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers) : Fin 11 × Bool :=
  Classical.choose (geometricFace_supportSlot_exists11 hgp t hgeneric f)

private theorem geometricFace_supportSlot11_spec
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (t : ℝ)
    (hgeneric : ∀ i j, i ≠ j →
      Frontier.FrontierSupport11.transverse t (centers i) ≠
        Frontier.FrontierSupport11.transverse t (centers j))
    (f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers) :
    (geometricFace_supportSlot11 hgp t hgeneric f).1 ∈ f.val ∧
      (if (geometricFace_supportSlot11 hgp t hgeneric f).2 then
        IsMaxOn (H t)
          {x | VoronoiCell centers
            (geometricFace_supportSlot11 hgp t hgeneric f).1 x} f.witness
      else IsMinOn (H t)
          {x | VoronoiCell centers
            (geometricFace_supportSlot11 hgp t hgeneric f).1 x} f.witness) :=
  Classical.choose_spec (geometricFace_supportSlot_exists11 hgp t hgeneric f)

private theorem geometricFace_supportSlot11_injective
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (t : ℝ)
    (hgeneric : ∀ i j, i ≠ j →
      Frontier.FrontierSupport11.transverse t (centers i) ≠
        Frontier.FrontierSupport11.transverse t (centers j)) :
    Function.Injective (geometricFace_supportSlot11 hgp t hgeneric) := by
  intro f g hslot
  let slot := geometricFace_supportSlot11 hgp t hgeneric f
  have hslotG : geometricFace_supportSlot11 hgp t hgeneric g = slot := by
    exact hslot.symm
  have hf := geometricFace_supportSlot11_spec hgp t hgeneric f
  have hg := geometricFace_supportSlot11_spec hgp t hgeneric g
  have hfCell : VoronoiCell centers slot.1 f.witness := by
    exact f.witness_mem hgp.2.1 slot.1 hf.1
  have hgMem : slot.1 ∈ g.val := by simpa [hslotG] using hg.1
  have hgCell : VoronoiCell centers slot.1 g.witness := by
    exact g.witness_mem hgp.2.1 slot.1 hgMem
  have hgExt : if slot.2 then
      IsMaxOn (H t) {x | VoronoiCell centers slot.1 x} g.witness
    else IsMinOn (H t) {x | VoronoiCell centers slot.1 x} g.witness := by
    simpa [hslotG] using hg.2
  have hw : f.witness = g.witness :=
    cellSupportedExtremum_unique11 t hgeneric slot.1 slot.2
      hfCell hgCell hf.2 hgExt
  exact Geometry.UnitDiskVoronoi.VoronoiFace.witness_injective
    hgp.2.1 hgp.2.2.1 hgp.2.2.2 hw

private def heightScale11 (t : ℝ) : ℝ := Real.sqrt (1 + t ^ 2)

private def diskHeightMaxPoint11 (t : ℝ) : Point :=
  (1 / heightScale11 t, t / heightScale11 t)

private def diskHeightMinPoint11 (t : ℝ) : Point :=
  (-1 / heightScale11 t, -t / heightScale11 t)

private theorem heightScale11_pos (t : ℝ) : 0 < heightScale11 t := by
  apply Real.sqrt_pos.mpr
  nlinarith [sq_nonneg t]

private theorem heightScale11_sq (t : ℝ) :
    (heightScale11 t) ^ 2 = 1 + t ^ 2 := by
  exact Real.sq_sqrt (by nlinarith [sq_nonneg t])

private theorem diskHeightMaxPoint11_unit (t : ℝ) :
    sqNorm (diskHeightMaxPoint11 t) = 1 := by
  have hs := heightScale11_pos t
  have hsq := heightScale11_sq t
  dsimp [diskHeightMaxPoint11, sqNorm] at ⊢
  field_simp [ne_of_gt hs]
  nlinarith

private theorem diskHeightMinPoint11_unit (t : ℝ) :
    sqNorm (diskHeightMinPoint11 t) = 1 := by
  have hs := heightScale11_pos t
  have hsq := heightScale11_sq t
  dsimp [diskHeightMinPoint11, sqNorm] at ⊢
  field_simp [ne_of_gt hs]
  nlinarith

private theorem diskHeightMaxPoint11_value (t : ℝ) :
    H t (diskHeightMaxPoint11 t) = heightScale11 t := by
  have hs := heightScale11_pos t
  have hsq := heightScale11_sq t
  dsimp [diskHeightMaxPoint11, H]
  field_simp [ne_of_gt hs]
  nlinarith

private theorem diskHeightMinPoint11_value (t : ℝ) :
    H t (diskHeightMinPoint11 t) = -heightScale11 t := by
  have hs := heightScale11_pos t
  have hsq := heightScale11_sq t
  dsimp [diskHeightMinPoint11, H]
  field_simp [ne_of_gt hs]
  nlinarith

private theorem height_transverse_sq_identity11 (t : ℝ) (p : Point) :
    (H t p) ^ 2 + (Frontier.FrontierSupport11.transverse t p) ^ 2 =
      (1 + t ^ 2) * sqNorm p := by
  dsimp [H, Frontier.FrontierSupport11.transverse, sqNorm]
  ring

private theorem height_bounds_on_unitDisk11 (t : ℝ) {p : Point}
    (hp : inUnitDisk p) :
    -heightScale11 t ≤ H t p ∧ H t p ≤ heightScale11 t := by
  have hnorm : sqNorm p ≤ 1 := (unitDisk_iff p).mp hp
  have hid := height_transverse_sq_identity11 t p
  have hsq := heightScale11_sq t
  have hs := heightScale11_pos t
  have htrans := sq_nonneg (Frontier.FrontierSupport11.transverse t p)
  have hHsq : (H t p) ^ 2 ≤ (heightScale11 t) ^ 2 := by
    nlinarith
  constructor
  · nlinarith [sq_nonneg (H t p - heightScale11 t)]
  · nlinarith [sq_nonneg (H t p + heightScale11 t)]

private theorem diskHeightMaxPoint11_isMax (t : ℝ) :
    IsMaxOn (H t) {p | inUnitDisk p} (diskHeightMaxPoint11 t) := by
  intro p hp
  rw [diskHeightMaxPoint11_value]
  exact (height_bounds_on_unitDisk11 t hp).2

private theorem diskHeightMinPoint11_isMin (t : ℝ) :
    IsMinOn (H t) {p | inUnitDisk p} (diskHeightMinPoint11 t) := by
  intro p hp
  rw [diskHeightMinPoint11_value]
  exact (height_bounds_on_unitDisk11 t hp).1

private theorem diskHeightPoints11_ne (t : ℝ) :
    diskHeightMinPoint11 t ≠ diskHeightMaxPoint11 t := by
  intro heq
  have hx := congrArg Prod.fst heq
  have hs := heightScale11_pos t
  dsimp [diskHeightMinPoint11, diskHeightMaxPoint11] at hx
  have hs0 : heightScale11 t ≠ 0 := ne_of_gt hs
  field_simp [hs0] at hx
  norm_num at hx

private theorem diskHeightPoints11_transverse_zero (t : ℝ) (isMax : Bool) :
    Frontier.FrontierSupport11.transverse t
      (if isMax then diskHeightMaxPoint11 t else diskHeightMinPoint11 t) = 0 := by
  have hs := heightScale11_pos t
  cases isMax <;>
    dsimp [diskHeightMaxPoint11, diskHeightMinPoint11,
      Frontier.FrontierSupport11.transverse] <;>
    field_simp [ne_of_gt hs] <;> ring

private noncomputable def diskHeightOwner11
    (centers : Fin 11 → Point) (t : ℝ) (isMax : Bool) : Fin 11 :=
  Classical.choose (closest_cell_exists centers
    (if isMax then diskHeightMaxPoint11 t else diskHeightMinPoint11 t)
    (by
      apply (unitDisk_iff _).2
      cases isMax
      · exact (diskHeightMinPoint11_unit t).le
      · exact (diskHeightMaxPoint11_unit t).le))

private theorem diskHeightOwner11_cell
    (centers : Fin 11 → Point) (t : ℝ) (isMax : Bool) :
    VoronoiCell centers (diskHeightOwner11 centers t isMax)
      (if isMax then diskHeightMaxPoint11 t else diskHeightMinPoint11 t) :=
  Classical.choose_spec (closest_cell_exists centers
    (if isMax then diskHeightMaxPoint11 t else diskHeightMinPoint11 t)
    (by
      apply (unitDisk_iff _).2
      cases isMax
      · exact (diskHeightMinPoint11_unit t).le
      · exact (diskHeightMaxPoint11_unit t).le))

private def diskHeightSlot11
    (centers : Fin 11 → Point) (t : ℝ) (isMax : Bool) : Fin 11 × Bool :=
  (diskHeightOwner11 centers t isMax, isMax)

private theorem diskHeightSlot11_supported
    (centers : Fin 11 → Point) (t : ℝ) (isMax : Bool) :
    if isMax then
      IsMaxOn (H t)
        {x | VoronoiCell centers (diskHeightSlot11 centers t isMax).1 x}
        (diskHeightMaxPoint11 t)
    else
      IsMinOn (H t)
        {x | VoronoiCell centers (diskHeightSlot11 centers t isMax).1 x}
        (diskHeightMinPoint11 t) := by
  cases isMax with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro x hx
      exact diskHeightMinPoint11_isMin t hx.1
  | true =>
      simp only [↓reduceIte]
      intro x hx
      exact diskHeightMaxPoint11_isMax t hx.1

private noncomputable def boundaryTieFinset11
    (centers : Fin 11 → Point) (hgp : GeneralPosition11 centers) : Finset Point :=
  (Geometry.UnitDiskVoronoi.boundaryTiePoints_finite centers hgp.1).toFinset

private abbrev BoundaryTie11
    (centers : Fin 11 → Point) (hgp : GeneralPosition11 centers) :=
  {p : Point // p ∈ boundaryTieFinset11 centers hgp}

private theorem BoundaryTie11.mem_tieSet
    {centers : Fin 11 → Point} {hgp : GeneralPosition11 centers}
    (p : BoundaryTie11 centers hgp) :
    p.val ∈ Geometry.UnitDiskVoronoi.boundaryTiePoints centers := by
  simpa [boundaryTieFinset11] using p.prop

private theorem boundaryTie_supportSlot_exists11
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (hwall : ∀ k, sqNorm (centers k) < 1)
    (t : ℝ)
    (hcenterGeneric : ∀ i j, i ≠ j →
      Frontier.FrontierSupport11.transverse t (centers i) ≠
        Frontier.FrontierSupport11.transverse t (centers j))
    (htieGeneric : ∀ p : BoundaryTie11 centers hgp,
      Frontier.FrontierSupport11.transverse t p.val ≠ 0)
    (p : BoundaryTie11 centers hgp) :
    ∃ slot : Fin 11 × Bool,
      VoronoiCell centers slot.1 p.val ∧
      (if slot.2 then
        IsMaxOn (H t) {x | VoronoiCell centers slot.1 x} p.val
      else IsMinOn (H t) {x | VoronoiCell centers slot.1 x} p.val) := by
  have hpSet := p.mem_tieSet
  change p.val ∈ ⋃ ij : Fin 11 × Fin 11,
    Geometry.UnitDiskVoronoi.boundaryPairTiePoints centers ij.1 ij.2 at hpSet
  obtain ⟨ij, hijData⟩ := Set.mem_iUnion.mp hpSet
  have hdata : ij.1 ≠ ij.2 ∧ sqNorm p.val = 1 ∧
      VoronoiCell centers ij.1 p.val ∧ VoronoiCell centers ij.2 p.val := by
    simpa [Geometry.UnitDiskVoronoi.boundaryPairTiePoints] using hijData
  obtain ⟨owner, howner, hsupported⟩ := boundarySwitch_supported11
    hgp t ij.1 ij.2 hdata.1 p.val hdata.2.1 hdata.2.2.1
    hdata.2.2.2 hwall (hcenterGeneric _ _ hdata.1)
    (htieGeneric p)
  have hownerCell : VoronoiCell centers owner p.val := by
    rcases howner with rfl | rfl
    · exact hdata.2.2.1
    · exact hdata.2.2.2
  rcases hsupported with hmax | hmin
  · exact ⟨(owner, true), hownerCell, by simpa using hmax⟩
  · exact ⟨(owner, false), hownerCell, by simpa using hmin⟩

private noncomputable def boundaryTie_supportSlot11
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (hwall : ∀ k, sqNorm (centers k) < 1)
    (t : ℝ)
    (hcenterGeneric : ∀ i j, i ≠ j →
      Frontier.FrontierSupport11.transverse t (centers i) ≠
        Frontier.FrontierSupport11.transverse t (centers j))
    (htieGeneric : ∀ p : BoundaryTie11 centers hgp,
      Frontier.FrontierSupport11.transverse t p.val ≠ 0)
    (p : BoundaryTie11 centers hgp) : Fin 11 × Bool :=
  Classical.choose (boundaryTie_supportSlot_exists11 hgp hwall t
    hcenterGeneric htieGeneric p)

private theorem boundaryTie_supportSlot11_spec
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (hwall : ∀ k, sqNorm (centers k) < 1)
    (t : ℝ)
    (hcenterGeneric : ∀ i j, i ≠ j →
      Frontier.FrontierSupport11.transverse t (centers i) ≠
        Frontier.FrontierSupport11.transverse t (centers j))
    (htieGeneric : ∀ p : BoundaryTie11 centers hgp,
      Frontier.FrontierSupport11.transverse t p.val ≠ 0)
    (p : BoundaryTie11 centers hgp) :
    VoronoiCell centers
        (boundaryTie_supportSlot11 hgp hwall t hcenterGeneric htieGeneric p).1 p.val ∧
      (if (boundaryTie_supportSlot11 hgp hwall t hcenterGeneric htieGeneric p).2 then
        IsMaxOn (H t) {x | VoronoiCell centers
          (boundaryTie_supportSlot11 hgp hwall t hcenterGeneric htieGeneric p).1 x} p.val
      else IsMinOn (H t) {x | VoronoiCell centers
          (boundaryTie_supportSlot11 hgp hwall t hcenterGeneric htieGeneric p).1 x} p.val) :=
  Classical.choose_spec (boundaryTie_supportSlot_exists11 hgp hwall t
    hcenterGeneric htieGeneric p)

private theorem boundaryTie_supportSlot11_injective
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (hwall : ∀ k, sqNorm (centers k) < 1)
    (t : ℝ)
    (hcenterGeneric : ∀ i j, i ≠ j →
      Frontier.FrontierSupport11.transverse t (centers i) ≠
        Frontier.FrontierSupport11.transverse t (centers j))
    (htieGeneric : ∀ p : BoundaryTie11 centers hgp,
      Frontier.FrontierSupport11.transverse t p.val ≠ 0) :
    Function.Injective
      (boundaryTie_supportSlot11 hgp hwall t hcenterGeneric htieGeneric) := by
  intro p q hpq
  let slot := boundaryTie_supportSlot11 hgp hwall t hcenterGeneric htieGeneric p
  have hqSlot : boundaryTie_supportSlot11 hgp hwall t
      hcenterGeneric htieGeneric q = slot := hpq.symm
  have hp := boundaryTie_supportSlot11_spec hgp hwall t
    hcenterGeneric htieGeneric p
  have hq := boundaryTie_supportSlot11_spec hgp hwall t
    hcenterGeneric htieGeneric q
  have hqCell : VoronoiCell centers slot.1 q.val := by simpa [hqSlot] using hq.1
  have hqExt : if slot.2 then
      IsMaxOn (H t) {x | VoronoiCell centers slot.1 x} q.val
    else IsMinOn (H t) {x | VoronoiCell centers slot.1 x} q.val := by
    simpa [hqSlot] using hq.2
  have hpvalq : p.val = q.val :=
    cellSupportedExtremum_unique11 t hcenterGeneric slot.1 slot.2
      hp.1 hqCell hp.2 hqExt
  exact Subtype.ext hpvalq

private abbrev GeometryBudgetEvent11
    (centers : Fin 11 → Point) (hgp : GeneralPosition11 centers) :=
  Sum (Sum (DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers)
    (BoundaryTie11 centers hgp)) Bool

private def geometryBudgetEventPoint11
    {centers : Fin 11 → Point} {hgp : GeneralPosition11 centers}
    (t : ℝ) : GeometryBudgetEvent11 centers hgp → Point
  | .inl (.inl f) => f.witness
  | .inl (.inr p) => p.val
  | .inr isMax =>
      if isMax then diskHeightMaxPoint11 t else diskHeightMinPoint11 t

private theorem geometricFace_witness_ne_boundaryTie11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (hcover : covers 11 centers ρ) (hgp : GeneralPosition11 centers)
    (f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers)
    (p : BoundaryTie11 centers hgp) : f.witness ≠ p.val := by
  intro heq
  have hfNorm := (f.witness_rods hcover hgp.2.1 hgp.2.2.1 hgp.2.2.2).1
  have hpNorm := Geometry.UnitDiskVoronoi.boundaryTiePoints_unit p.mem_tieSet
  rw [heq, hpNorm] at hfNorm
  linarith

private theorem geometricFace_witness_ne_diskHeightPoint11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (hcover : covers 11 centers ρ) (hgp : GeneralPosition11 centers)
    (t : ℝ) (f : DiskCovering.N11.Lower.Classification.GeometryFaces11.GeometricFace11 centers)
    (isMax : Bool) :
    f.witness ≠
      (if isMax then diskHeightMaxPoint11 t else diskHeightMinPoint11 t) := by
  intro heq
  have hfNorm := (f.witness_rods hcover hgp.2.1 hgp.2.2.1 hgp.2.2.2).1
  have hpNorm : sqNorm
      (if isMax then diskHeightMaxPoint11 t else diskHeightMinPoint11 t) = 1 := by
    cases isMax
    · exact diskHeightMinPoint11_unit t
    · exact diskHeightMaxPoint11_unit t
  rw [heq, hpNorm] at hfNorm
  linarith

private theorem boundaryTie_ne_diskHeightPoint11
    {centers : Fin 11 → Point} {hgp : GeneralPosition11 centers}
    (t : ℝ)
    (htieGeneric : ∀ p : BoundaryTie11 centers hgp,
      Frontier.FrontierSupport11.transverse t p.val ≠ 0)
    (p : BoundaryTie11 centers hgp) (isMax : Bool) :
    p.val ≠
      (if isMax then diskHeightMaxPoint11 t else diskHeightMinPoint11 t) := by
  intro heq
  apply htieGeneric p
  rw [heq]
  exact diskHeightPoints11_transverse_zero t isMax

private theorem geometryBudgetEventPoint11_injective
    {centers : Fin 11 → Point} {ρ : ℝ}
    (hcover : covers 11 centers ρ) (hgp : GeneralPosition11 centers)
    (t : ℝ)
    (htieGeneric : ∀ p : BoundaryTie11 centers hgp,
      Frontier.FrontierSupport11.transverse t p.val ≠ 0) :
    Function.Injective (geometryBudgetEventPoint11 (hgp := hgp) t) := by
  intro e₁ e₂ heq
  rcases e₁ with (f₁ | p₁) | b₁ <;>
    rcases e₂ with (f₂ | p₂) | b₂
  · congr 2
    exact Geometry.UnitDiskVoronoi.VoronoiFace.witness_injective
      hgp.2.1 hgp.2.2.1 hgp.2.2.2 heq
  · exact False.elim
      (geometricFace_witness_ne_boundaryTie11 hcover hgp f₁ p₂ heq)
  · exact False.elim
      (geometricFace_witness_ne_diskHeightPoint11 hcover hgp t f₁ b₂ heq)
  · exact False.elim
      (geometricFace_witness_ne_boundaryTie11 hcover hgp f₂ p₁ heq.symm)
  · congr 2
    exact Subtype.ext heq
  · exact False.elim (boundaryTie_ne_diskHeightPoint11 t htieGeneric p₁ b₂ heq)
  · exact False.elim
      (geometricFace_witness_ne_diskHeightPoint11 hcover hgp t f₂ b₁ heq.symm)
  · exact False.elim
      (boundaryTie_ne_diskHeightPoint11 t htieGeneric p₂ b₁ heq.symm)
  · congr 2
    cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (diskHeightPoints11_ne t heq)
    · exact False.elim (diskHeightPoints11_ne t heq.symm)
    · rfl

private noncomputable def geometryBudgetEventSlot11
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (hwall : ∀ k, sqNorm (centers k) < 1)
    (t : ℝ)
    (hcenterGeneric : ∀ i j, i ≠ j →
      Frontier.FrontierSupport11.transverse t (centers i) ≠
        Frontier.FrontierSupport11.transverse t (centers j))
    (htieGeneric : ∀ p : BoundaryTie11 centers hgp,
      Frontier.FrontierSupport11.transverse t p.val ≠ 0) :
    GeometryBudgetEvent11 centers hgp → Fin 11 × Bool
  | .inl (.inl f) => geometricFace_supportSlot11 hgp t hcenterGeneric f
  | .inl (.inr p) =>
      boundaryTie_supportSlot11 hgp hwall t hcenterGeneric htieGeneric p
  | .inr isMax => diskHeightSlot11 centers t isMax

private theorem geometryBudgetEventSlot11_cell
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (hwall : ∀ k, sqNorm (centers k) < 1)
    (t : ℝ)
    (hcenterGeneric : ∀ i j, i ≠ j →
      Frontier.FrontierSupport11.transverse t (centers i) ≠
        Frontier.FrontierSupport11.transverse t (centers j))
    (htieGeneric : ∀ p : BoundaryTie11 centers hgp,
      Frontier.FrontierSupport11.transverse t p.val ≠ 0)
    (e : GeometryBudgetEvent11 centers hgp) :
    VoronoiCell centers
      (geometryBudgetEventSlot11 hgp hwall t hcenterGeneric htieGeneric e).1
      (geometryBudgetEventPoint11 t e) := by
  rcases e with (f | p) | isMax
  · have hs := geometricFace_supportSlot11_spec hgp t hcenterGeneric f
    exact f.witness_mem hgp.2.1 _ hs.1
  · exact (boundaryTie_supportSlot11_spec hgp hwall t
      hcenterGeneric htieGeneric p).1
  · exact diskHeightOwner11_cell centers t isMax

private theorem geometryBudgetEventSlot11_supported
    {centers : Fin 11 → Point} (hgp : GeneralPosition11 centers)
    (hwall : ∀ k, sqNorm (centers k) < 1)
    (t : ℝ)
    (hcenterGeneric : ∀ i j, i ≠ j →
      Frontier.FrontierSupport11.transverse t (centers i) ≠
        Frontier.FrontierSupport11.transverse t (centers j))
    (htieGeneric : ∀ p : BoundaryTie11 centers hgp,
      Frontier.FrontierSupport11.transverse t p.val ≠ 0)
    (e : GeometryBudgetEvent11 centers hgp) :
    let slot := geometryBudgetEventSlot11 hgp hwall t
      hcenterGeneric htieGeneric e
    if slot.2 then
      IsMaxOn (H t) {x | VoronoiCell centers slot.1 x}
        (geometryBudgetEventPoint11 t e)
    else
      IsMinOn (H t) {x | VoronoiCell centers slot.1 x}
        (geometryBudgetEventPoint11 t e) := by
  rcases e with (f | p) | isMax
  · exact (geometricFace_supportSlot11_spec hgp t hcenterGeneric f).2
  · exact (boundaryTie_supportSlot11_spec hgp hwall t
      hcenterGeneric htieGeneric p).2
  · cases isMax with
    | false =>
        simpa [geometryBudgetEventSlot11, geometryBudgetEventPoint11,
          diskHeightSlot11] using
          (diskHeightSlot11_supported centers t false)
    | true =>
        simpa [geometryBudgetEventSlot11, geometryBudgetEventPoint11,
          diskHeightSlot11] using
          (diskHeightSlot11_supported centers t true)

theorem geometricFace_boundary_budget11
    {centers : Fin 11 → Point} {ρ : ℝ}
    (hcover : covers 11 centers ρ) (hρ : ρ < radius)
    (hgp : GeneralPosition11 centers)
    (hwallRadius : ∀ k, sqNorm (centers k) < 1 - ρ ^ 2)
    (hnoReturn : ∀ i A C, sqNorm A = 1 → sqNorm C = 1 →
      VoronoiCell centers i A → VoronoiCell centers i C →
      ∀ x, CircularCap A C x → VoronoiCell centers i x) :
    (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 centers).length +
      (unitBoundaryCells centers).card + 2 ≤ 22 := by
  classical
  let arc : ∀ i : BoundaryOwner11 centers,
      BoundaryArcWitness11 centers i.val := fun i =>
    boundaryArcWitness11 hcover hρ hgp hwallRadius hnoReturn i
  have hBtie := boundaryCells_card_le_tiePoints11 hgp arc
  let tieEnum : Fin (boundaryTieFinset11 centers hgp).card ≃
      BoundaryTie11 centers hgp :=
    (Finset.equivFinOfCardEq
      (s := boundaryTieFinset11 centers hgp) rfl).symm
  let anchors : Fin (boundaryTieFinset11 centers hgp).card → Point :=
    fun k => (tieEnum k).val
  have hanchors : ∀ k, sqNorm (anchors k) = 1 := by
    intro k
    exact Geometry.UnitDiskVoronoi.boundaryTiePoints_unit (tieEnum k).mem_tieSet
  obtain ⟨t, hcenterGeneric, hanchorGeneric⟩ :=
    exists_diagram_height11 hgp anchors hanchors
  have htieGeneric : ∀ p : BoundaryTie11 centers hgp,
      Frontier.FrontierSupport11.transverse t p.val ≠ 0 := by
    intro p
    let k : Fin (boundaryTieFinset11 centers hgp).card := tieEnum.symm p
    have hk := hanchorGeneric k
    have heq : tieEnum k = p := tieEnum.apply_symm_apply p
    simpa [anchors, heq] using hk
  have hwall : ∀ k, sqNorm (centers k) < 1 := by
    intro k
    nlinarith [hwallRadius k, sq_nonneg ρ]
  let point := geometryBudgetEventPoint11 (hgp := hgp) t
  let slot := geometryBudgetEventSlot11 hgp hwall t
    hcenterGeneric htieGeneric
  have hpointInjective : Function.Injective point :=
    geometryBudgetEventPoint11_injective hcover hgp t htieGeneric
  have hslotPoint : ∀ e f, slot e = slot f → point e = point f := by
    intro e f hef
    let s := slot e
    have hsf : slot f = s := hef.symm
    have heCell := geometryBudgetEventSlot11_cell hgp hwall t
      hcenterGeneric htieGeneric e
    have hfCell : VoronoiCell centers s.1 (point f) := by
      simpa [slot, s, hsf] using
        geometryBudgetEventSlot11_cell hgp hwall t
          hcenterGeneric htieGeneric f
    have heExt := geometryBudgetEventSlot11_supported hgp hwall t
      hcenterGeneric htieGeneric e
    have hfExt : if s.2 then
        IsMaxOn (H t) {x | VoronoiCell centers s.1 x} (point f)
      else IsMinOn (H t) {x | VoronoiCell centers s.1 x} (point f) := by
      simpa [slot, s, hsf] using
        geometryBudgetEventSlot11_supported hgp hwall t
          hcenterGeneric htieGeneric f
    exact cellSupportedExtremum_unique11 t hcenterGeneric s.1 s.2
      (by simpa [slot, s] using heCell) hfCell
      (by simpa [slot, s] using heExt) hfExt
  have hcard : Fintype.card (GeometryBudgetEvent11 centers hgp) ≤ 22 := by
    exact Frontier.FrontierSupport11.event_budget point hpointInjective slot hslotPoint
  have hTieCard : Fintype.card (BoundaryTie11 centers hgp) =
      (Geometry.UnitDiskVoronoi.boundaryTiePoints centers).ncard := by
    rw [Fintype.card_coe]
    rw [boundaryTieFinset11]
    exact (Set.ncard_eq_toFinset_card _
      (Geometry.UnitDiskVoronoi.boundaryTiePoints_finite centers hgp.1)).symm
  have hcardEq : Fintype.card (GeometryBudgetEvent11 centers hgp) =
      (DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11 centers).length +
        (Geometry.UnitDiskVoronoi.boundaryTiePoints centers).ncard + 2 := by
    simp [GeometryBudgetEvent11, DiskCovering.N11.Lower.Classification.GeometryFaces11.canonicalFaceRows11_length,
      hTieCard, Fintype.card_sum, Fintype.card_coe]
  rw [hcardEq] at hcard
  omega

end
end DiskCovering.N11.Lower.Classification.ProofTasks

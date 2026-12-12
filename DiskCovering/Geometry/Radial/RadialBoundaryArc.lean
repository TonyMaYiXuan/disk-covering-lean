module

public import DiskCovering.Geometry.Radial.RadialNormalization
public import DiskCovering.Geometry.UnitDiskVoronoi.Boundary

@[expose] public section

/-!
single boundary arcs for normalized actual covers.

The lifted-interval argument uses the scalar cap assumptions 0 < η < 1/4 and
r < sin(pi*η).  Circle parametrization, compactness of boundary ownership,
and local boundary tie switching are supplied by existing common modules.
The final actual-cover theorem derives no-return from radial normalization;
it does not assume a boundary arc partition or a wheel classification.
-/

namespace DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryArc
open DiskCovering.Geometry.UnitDiskVoronoi (boundaryCellParamSet boundaryCellParamSet_isClosed boundaryPoint boundaryPoint_chord_sq boundaryPoint_period_one boundaryPoint_short_arc_cap boundaryPoint_sqNorm exists_boundary_turn_param)
open DiskCovering.Geometry.Basic (sqNorm sqNorm_nonneg vadd vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)
open DiskCovering.Geometry.Circle (CircularCap)

open DiskCovering.Geometry.Radial.RadialNormalization
open scoped Topology

noncomputable section

/-- The ownership parameters in a short, centered real lift of the circle. -/
def liftedCellTurns {n : ℕ} (centers : Fin n → Point)
    (i : Fin n) (anchor η : ℝ) : Set ℝ :=
  Set.Icc (anchor - η) (anchor + η) ∩ boundaryCellParamSet centers i

private theorem sqDist_le_four_of_common_center {p q c : Point} {ρ : ℝ}
    (hp : sqDist p c ≤ ρ^2) (hq : sqDist q c ≤ ρ^2) :
    sqDist p q ≤ 4 * ρ^2 := by
  have hnonneg := sqNorm_nonneg (vadd (vsub p c) (vsub q c))
  unfold sqNorm vadd vsub at hnonneg
  unfold sqDist at hp hq ⊢
  nlinarith

/-- Any two unit-circle points in a single cell of an actual cover have circular
turn separation below any certified real cap η with r < sin(pi*η). -/
theorem boundary_cell_turn_diameter {n : ℕ} {centers : Fin n → Point}
    {ρ η : ℝ} (hcover : covers n centers ρ)
    (hηpos : 0 < η) (hηQuarter : η < 1/4)
    (hρ : ρ < Real.sin (Real.pi * η))
    (i : Fin n) (u v : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (huCell : VoronoiCell centers i (boundaryPoint u))
    (hvCell : VoronoiCell centers i (boundaryPoint v)) :
    min |u-v| (1-|u-v|) < η := by
  let d : ℝ := |u-v|
  let τ : ℝ := min d (1-d)
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := by
    dsimp [d]
    rw [abs_le]
    constructor <;> linarith
  have ht0 : 0 ≤ τ := by
    by_cases hhalf : d ≤ 1-d
    · have hmin : τ = d := by dsimp [τ]; exact min_eq_left hhalf
      rw [hmin]
      exact hd0
    · have hmin : τ = 1-d := by
        dsimp [τ]
        exact min_eq_right (le_of_lt (lt_of_not_ge hhalf))
      rw [hmin]
      linarith
  have ht1 : τ ≤ 1/2 := by
    by_cases hhalf : d ≤ 1/2
    · have hmin : τ = d := by
        dsimp [τ]
        exact min_eq_left (by linarith)
      rw [hmin]
      exact hhalf
    · have hmin : τ = 1-d := by
        dsimp [τ]
        exact min_eq_right (by linarith)
      rw [hmin]
      linarith
  have hsinAbs :
      (Real.sin (Real.pi * (u-v)))^2 = (Real.sin (Real.pi*d))^2 := by
    by_cases h : 0 ≤ u-v
    · have hd' : d = u-v := by simp [d, abs_of_nonneg h]
      rw [hd']
    · have hd' : d = -(u-v) := by
        simp [d, abs_of_neg (lt_of_not_ge h)]
      rw [hd', mul_neg, Real.sin_neg]
      ring
  have hsinTau :
      (Real.sin (Real.pi*d))^2 = (Real.sin (Real.pi*τ))^2 := by
    by_cases hhalf : d ≤ 1/2
    · have hmin : τ = d := by
        dsimp [τ]
        exact min_eq_left (by linarith)
      rw [hmin]
    · have hmin : τ = 1-d := by
        dsimp [τ]
        exact min_eq_right (by linarith)
      rw [hmin]
      have hsin : Real.sin (Real.pi*d) = Real.sin (Real.pi*(1-d)) := by
        calc
          Real.sin (Real.pi*d) = Real.sin (Real.pi-Real.pi*d) :=
            (Real.sin_pi_sub (Real.pi*d)).symm
          _ = Real.sin (Real.pi*(1-d)) := by congr 1; ring
      rw [hsin]
  have huDist := cell_distance_le hcover huCell
  have hvDist := cell_distance_le hcover hvCell
  have hchord := sqDist_le_four_of_common_center huDist hvDist
  have hchordEq := boundaryPoint_chord_sq u v
  have hchordTau :
      sqDist (boundaryPoint u) (boundaryPoint v) =
        4 * (Real.sin (Real.pi*τ))^2 := by
    rw [hchordEq, hsinAbs, hsinTau]
  have hsinSq : (Real.sin (Real.pi*τ))^2 ≤ ρ^2 := by
    nlinarith [hchord, hchordTau]
  have hpiTau : Real.pi*τ ≤ Real.pi/2 := by
    calc
      Real.pi*τ ≤ Real.pi*(1/2) :=
        mul_le_mul_of_nonneg_left ht1 (le_of_lt Real.pi_pos)
      _ = Real.pi/2 := by ring
  have hsinNonneg : 0 ≤ Real.sin (Real.pi*τ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (le_of_lt Real.pi_pos) ht0)
      (hpiTau.trans (by linarith [Real.pi_pos]))
  have hsinLe : Real.sin (Real.pi*τ) ≤ ρ := by
    nlinarith [hsinSq, hcover.1]
  by_contra hnot
  have hcap : η ≤ τ := by
    simpa [τ, d] using (le_of_not_gt hnot)
  have hcap0 : 0 ≤ η := hηpos.le
  have hcapHalf : η ≤ 1/2 := by linarith [hηQuarter]
  have hmemCap : Real.pi*η ∈
      Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor
    · have hnonneg : 0 ≤ Real.pi*η :=
        mul_nonneg (le_of_lt Real.pi_pos) hcap0
      linarith [Real.pi_pos]
    · calc
        Real.pi*η ≤ Real.pi*(1/2) :=
          mul_le_mul_of_nonneg_left hcapHalf (le_of_lt Real.pi_pos)
        _ = Real.pi/2 := by ring
  have hmemτ : Real.pi*τ ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor
    · have hnonneg : 0 ≤ Real.pi*τ := mul_nonneg (le_of_lt Real.pi_pos) ht0
      linarith [Real.pi_pos]
    · calc
        Real.pi*τ ≤ Real.pi*(1/2) :=
          mul_le_mul_of_nonneg_left ht1 (le_of_lt Real.pi_pos)
        _ = Real.pi/2 := by ring
  have hangle : Real.pi*η ≤ Real.pi*τ :=
    mul_le_mul_of_nonneg_left hcap (le_of_lt Real.pi_pos)
  have hsinMono := Real.monotoneOn_sin hmemCap hmemτ hangle
  have hrSin := hρ
  linarith

/-- The same strict cap estimate for a lifted pair whose linear separation
is already known to be the short arc. -/
theorem boundary_cell_linear_turn_diameter {n : ℕ}
    {centers : Fin n → Point} {ρ η : ℝ}
    (hcover : covers n centers ρ) (hηpos : 0 < η) (hηQuarter : η < 1/4)
    (hρ : ρ < Real.sin (Real.pi * η))
    (i : Fin n) (u v : ℝ) (hspan : |u-v| ≤ 1/2)
    (huCell : VoronoiCell centers i (boundaryPoint u))
    (hvCell : VoronoiCell centers i (boundaryPoint v)) :
    |u-v| < η := by
  let d : ℝ := |u-v|
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hdHalf : d ≤ 1/2 := by simpa [d] using hspan
  have hsinAbs :
      (Real.sin (Real.pi * (u-v)))^2 = (Real.sin (Real.pi*d))^2 := by
    by_cases h : 0 ≤ u-v
    · have hd' : d = u-v := by simp [d, abs_of_nonneg h]
      rw [hd']
    · have hd' : d = -(u-v) := by
        simp [d, abs_of_neg (lt_of_not_ge h)]
      rw [hd', mul_neg, Real.sin_neg]
      ring
  have huDist := cell_distance_le hcover huCell
  have hvDist := cell_distance_le hcover hvCell
  have hchord := sqDist_le_four_of_common_center huDist hvDist
  have hchordEq := boundaryPoint_chord_sq u v
  have hchordShort :
      sqDist (boundaryPoint u) (boundaryPoint v) =
        4 * (Real.sin (Real.pi*d))^2 := by
    rw [hchordEq, hsinAbs]
  have hsinSq : (Real.sin (Real.pi*d))^2 ≤ ρ^2 := by
    nlinarith [hchord, hchordShort]
  have hpiD : Real.pi*d ≤ Real.pi/2 := by
    calc
      Real.pi*d ≤ Real.pi*(1/2) :=
        mul_le_mul_of_nonneg_left hdHalf (le_of_lt Real.pi_pos)
      _ = Real.pi/2 := by ring
  have hsinNonneg : 0 ≤ Real.sin (Real.pi*d) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (le_of_lt Real.pi_pos) hd0)
      (hpiD.trans (by linarith [Real.pi_pos]))
  have hsinLe : Real.sin (Real.pi*d) ≤ ρ := by
    nlinarith [hsinSq, hcover.1]
  by_contra hnot
  have hcap : η ≤ d := by
    simpa [d] using (le_of_not_gt hnot)
  have hcap0 : 0 ≤ η := hηpos.le
  have hcapHalf : η ≤ 1/2 := by linarith [hηQuarter]
  have hmemCap : Real.pi*η ∈
      Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor
    · have hnonneg : 0 ≤ Real.pi*η :=
        mul_nonneg (le_of_lt Real.pi_pos) hcap0
      linarith [Real.pi_pos]
    · calc
        Real.pi*η ≤ Real.pi*(1/2) :=
          mul_le_mul_of_nonneg_left hcapHalf (le_of_lt Real.pi_pos)
        _ = Real.pi/2 := by ring
  have hmemD : Real.pi*d ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor
    · have hnonneg : 0 ≤ Real.pi*d := mul_nonneg (le_of_lt Real.pi_pos) hd0
      linarith [Real.pi_pos]
    · exact hpiD
  have hangle : Real.pi*η ≤ Real.pi*d :=
    mul_le_mul_of_nonneg_left hcap (le_of_lt Real.pi_pos)
  have hsinMono := Real.monotoneOn_sin hmemCap hmemD hangle
  have hrSin := hρ
  linarith

theorem liftedCellTurns_isCompact {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (anchor η : ℝ) :
    IsCompact (liftedCellTurns centers i anchor η) := by
  unfold liftedCellTurns
  apply IsCompact.of_isClosed_subset isCompact_Icc
    (isClosed_Icc.inter (boundaryCellParamSet_isClosed centers i))
  intro u hu
  exact hu.1

theorem liftedCellTurns_is_interval {n : ℕ}
    (centers : Fin n → Point) {r η : ℝ}
    (hcover : covers n centers r) (hηpos : 0 < η) (hηQuarter : η < 1/4)
    (hr : r < Real.sin (Real.pi * η))
    (i : Fin n) (anchor : ℝ)
    (hnoReturn : ∀ a b, sqNorm a = 1 → sqNorm b = 1 →
      VoronoiCell centers i a → VoronoiCell centers i b →
      ∀ x, CircularCap a b x → VoronoiCell centers i x)
    (hanchor : VoronoiCell centers i (boundaryPoint anchor)) :
    ∃ lo hi, lo ≤ hi ∧ hi-lo < η ∧
      liftedCellTurns centers i anchor η = Set.Icc lo hi := by
  have hc0 : 0 ≤ η := hηpos.le
  have hc2 : 2*η < 1/2 := by linarith [hηQuarter]
  let S := liftedCellTurns centers i anchor η
  have hSne : S.Nonempty := by
    refine ⟨anchor, ?_⟩
    change anchor ∈ Set.Icc (anchor-η)
      (anchor+η) ∩ boundaryCellParamSet centers i
    exact ⟨⟨by linarith [hc0], by linarith [hc0]⟩,
      by simpa [boundaryCellParamSet] using hanchor⟩
  have hScompact : IsCompact S := liftedCellTurns_isCompact centers i anchor η
  have hId : ContinuousOn (fun x : ℝ => x) S := continuousOn_id
  obtain ⟨lo, hloMem, hloMin⟩ := hScompact.exists_isMinOn hSne hId
  obtain ⟨hi, hhiMem, hhiMax⟩ := hScompact.exists_isMaxOn hSne hId
  have hloMin' : ∀ x ∈ S, lo ≤ x := by simpa only [isMinOn_iff] using hloMin
  have hhiMax' : ∀ x ∈ S, x ≤ hi := by simpa only [isMaxOn_iff] using hhiMax
  have hloMem' : lo ∈ liftedCellTurns centers i anchor η := by
    simpa [S] using hloMem
  have hhiMem' : hi ∈ liftedCellTurns centers i anchor η := by
    simpa [S] using hhiMem
  have hloPair : lo ∈ Set.Icc (anchor-η)
      (anchor+η) ∧
      lo ∈ boundaryCellParamSet centers i := by
    simpa only [liftedCellTurns, Set.mem_inter_iff] using hloMem'
  have hhiPair : hi ∈ Set.Icc (anchor-η)
      (anchor+η) ∧
      hi ∈ boundaryCellParamSet centers i := by
    simpa only [liftedCellTurns, Set.mem_inter_iff] using hhiMem'
  have hloBand := hloPair.1
  have hhiBand := hhiPair.1
  have hloCell : VoronoiCell centers i (boundaryPoint lo) := by
    simpa [boundaryCellParamSet] using hloPair.2
  have hhiCell : VoronoiCell centers i (boundaryPoint hi) := by
    simpa [boundaryCellParamSet] using hhiPair.2
  have hlohi : lo ≤ hi := hloMin' hi hhiMem
  have hspanHalf : hi-lo < 1/2 := by
    have hle : hi-lo ≤ 2*η := by
      nlinarith [hloBand.1, hhiBand.2]
    exact hle.trans_lt hc2
  have hspan : hi-lo < η := by
    have hdiam := boundary_cell_linear_turn_diameter hcover hηpos hηQuarter hr i lo hi
      (by simpa [abs_of_nonpos (sub_nonpos.mpr hlohi)] using hspanHalf.le)
      hloCell hhiCell
    simpa [abs_of_nonpos (sub_nonpos.mpr hlohi)] using hdiam
  have hsubset : S ⊆ Set.Icc lo hi := by
    intro x hx
    exact ⟨hloMin' x hx, hhiMax' x hx⟩
  have hreverse : Set.Icc lo hi ⊆ S := by
    intro x hx
    have hcap := boundaryPoint_short_arc_cap hx.1 hx.2 (by linarith [hspanHalf])
    have hxCell := hnoReturn (boundaryPoint lo) (boundaryPoint hi)
      (boundaryPoint_sqNorm lo) (boundaryPoint_sqNorm hi)
      hloCell hhiCell (boundaryPoint x) hcap
    have hxBand : x ∈ Set.Icc (anchor-η)
        (anchor+η) := by
      constructor <;> linarith [hx.1, hx.2, hloBand.1, hhiBand.2]
    change x ∈ liftedCellTurns centers i anchor η
    exact (Set.mem_inter_iff x _ _).2 ⟨hxBand,
      by simpa [boundaryCellParamSet] using hxCell⟩
  exact ⟨lo, hi, hlohi, hspan, Set.Subset.antisymm hsubset hreverse⟩

theorem contact_has_lifted_representative {n : ℕ}
    (centers : Fin n → Point) {r η : ℝ}
    (hcover : covers n centers r) (hηpos : 0 < η) (hηQuarter : η < 1/4)
    (hr : r < Real.sin (Real.pi * η)) (i : Fin n)
    (u0 u : ℝ) (hu0 : 0 ≤ u0 ∧ u0 ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (h0Cell : VoronoiCell centers i (boundaryPoint u0))
    (hCell : VoronoiCell centers i (boundaryPoint u)) :
    ∃ v, v ∈ liftedCellTurns centers i u0 η ∧
      (v = u ∨ v = u+1 ∨ v+1 = u) := by
  have hdiam := boundary_cell_turn_diameter hcover hηpos hηQuarter hr i u0 u hu0 hu h0Cell hCell
  let d : ℝ := |u0-u|
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d ≤ 1 := by
    dsimp [d]
    rw [abs_le]
    constructor <;> linarith [hu0.1, hu0.2, hu.1, hu.2]
  have hcap : 0 < η := hηpos
  have makeMem {v : ℝ} (habs : |v-u0| ≤ η)
      (hvCell : VoronoiCell centers i (boundaryPoint v)) :
      v ∈ liftedCellTurns centers i u0 η := by
    change v ∈ Set.Icc (u0-η)
      (u0+η) ∩ boundaryCellParamSet centers i
    have hb := abs_le.mp habs
    exact (Set.mem_inter_iff v _ _).2
      ⟨by constructor <;> linarith [hb.1, hb.2],
        by simpa [boundaryCellParamSet] using hvCell⟩
  by_cases hnear : d ≤ 1-d
  · have hmin : min d (1-d) = d := min_eq_left hnear
    rw [hmin] at hdiam
    have hdCap : d ≤ η := le_of_lt hdiam
    refine ⟨u, makeMem ?_ hCell, Or.inl rfl⟩
    simpa [d, abs_sub_comm] using hdCap
  · have hmin : min d (1-d) = 1-d := min_eq_right (le_of_not_ge hnear)
    rw [hmin] at hdiam
    have hwrap : 1-d < η := hdiam
    have hdhalf : 1/2 < d := by linarith
    by_cases h0u : u0 ≤ u
    · have hdEq : d = u-u0 := by
        dsimp [d]
        rw [abs_of_nonpos (sub_nonpos.mpr h0u)]
        ring
      let v : ℝ := u-1
      have hdist : |v-u0| = 1-d := by
        have harg : v-u0 = -(1-d) := by dsimp [v]; rw [hdEq]; ring
        rw [harg, abs_neg, abs_of_nonneg (by linarith [hd1])]
      have hperiod : boundaryPoint v = boundaryPoint u := by
        dsimp [v]
        calc
          boundaryPoint (u-1) = boundaryPoint ((u-1)+1) :=
            (boundaryPoint_period_one (u-1)).symm
          _ = boundaryPoint u := by congr 1; ring
      refine ⟨v, makeMem (by rw [hdist]; exact le_of_lt hwrap) ?_,
        Or.inr (Or.inr ?_)⟩
      · rw [hperiod]
        exact hCell
      · dsimp [v]
        ring
    · have huBelow : u < u0 := lt_of_not_ge h0u
      have hdEq : d = u0-u := by
        dsimp [d]
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt huBelow))]
      let v : ℝ := u+1
      have hdist : |v-u0| = 1-d := by
        have harg : v-u0 = 1-d := by dsimp [v]; rw [hdEq]; ring
        rw [harg, abs_of_nonneg (by linarith [hd1])]
      have hperiod : boundaryPoint v = boundaryPoint u := by
        dsimp [v]
        exact boundaryPoint_period_one u
      refine ⟨v, makeMem (by rw [hdist]; exact le_of_lt hwrap) ?_,
        Or.inr (Or.inl ?_)⟩
      · rw [hperiod]
        exact hCell
      · rfl

theorem unitBoundaryCell_has_single_lifted_interval {n : ℕ}
    (centers : Fin n → Point) {r η : ℝ}
    (hcover : covers n centers r) (hηpos : 0 < η) (hηQuarter : η < 1/4)
    (hr : r < Real.sin (Real.pi * η))
    (hnoReturn : ∀ i a b,
      sqNorm a = 1 → sqNorm b = 1 → VoronoiCell centers i a →
      VoronoiCell centers i b → ∀ x, CircularCap a b x → VoronoiCell centers i x)
    (i : Fin n) (hi : i ∈ unitBoundaryCells centers) :
    ∃ anchor lo upper, anchor ∈ Set.Icc (0 : ℝ) 1 ∧
      VoronoiCell centers i (boundaryPoint anchor) ∧ lo ≤ upper ∧
      upper-lo < η ∧
      liftedCellTurns centers i anchor η = Set.Icc lo upper := by
  classical
  have hi' : i ∈ Finset.univ.filter
      (fun j => ∃ p, sqNorm p = 1 ∧ VoronoiCell centers j p) := by
    simpa [unitBoundaryCells] using hi
  rcases (Finset.mem_filter.mp hi').2 with ⟨p, hpNorm, hpCell⟩
  obtain ⟨anchor, hanchorRange, hanchorEq⟩ := exists_boundary_turn_param hpNorm
  have hanchorCell : VoronoiCell centers i (boundaryPoint anchor) := by
    rw [hanchorEq]
    exact hpCell
  obtain ⟨lo, upper, hloUpper, hspan, hinterval⟩ :=
    liftedCellTurns_is_interval centers hcover hηpos hηQuarter hr i anchor
      (fun a b ha hb hca hcb x hx => hnoReturn i a b ha hb hca hcb x hx)
      hanchorCell
  exact ⟨anchor, lo, upper, hanchorRange, hanchorCell,
    hloUpper, hspan, hinterval⟩

theorem boundaryCell_contact_lies_in_one_lifted_interval {n : ℕ}
    (centers : Fin n → Point) {r η : ℝ}
    (hcover : covers n centers r) (hηpos : 0 < η) (hηQuarter : η < 1/4)
    (hr : r < Real.sin (Real.pi * η))
    (hnoReturn : ∀ i a b, sqNorm a = 1 → sqNorm b = 1 →
      VoronoiCell centers i a → VoronoiCell centers i b →
      ∀ x, CircularCap a b x → VoronoiCell centers i x)
    (i : Fin n) (hi : i ∈ unitBoundaryCells centers) :
    ∃ anchor lo upper, anchor ∈ Set.Icc (0 : ℝ) 1 ∧
      VoronoiCell centers i (boundaryPoint anchor) ∧ lo ≤ upper ∧
      upper-lo < η ∧
      liftedCellTurns centers i anchor η = Set.Icc lo upper ∧
      ∀ u, u ∈ Set.Icc (0 : ℝ) 1 →
        VoronoiCell centers i (boundaryPoint u) →
        ∃ v, v ∈ Set.Icc lo upper ∧ boundaryPoint v = boundaryPoint u := by
  obtain ⟨anchor, lo, upper, hanchorRange, hanchorCell, hloUpper,
    hspan, hinterval⟩ := unitBoundaryCell_has_single_lifted_interval
      centers hcover hηpos hηQuarter hr hnoReturn i hi
  refine ⟨anchor, lo, upper, hanchorRange, hanchorCell,
    hloUpper, hspan, hinterval, ?_⟩
  intro u hu huCell
  obtain ⟨v, hvLift, hrep⟩ := contact_has_lifted_representative
    centers hcover hηpos hηQuarter hr i anchor u hanchorRange hu hanchorCell huCell
  have hvIcc : v ∈ Set.Icc lo upper := by
    rw [← hinterval]
    exact hvLift
  have hvpoint : boundaryPoint v = boundaryPoint u := by
    rcases hrep with h | h | h
    · exact congrArg boundaryPoint h
    · rw [h]
      exact boundaryPoint_period_one u
    · have hvEq : v = u-1 := by linarith
      rw [hvEq]
      have hp := (boundaryPoint_period_one (u-1)).symm
      simpa using hp
  exact ⟨v, hvIcc, hvpoint⟩

/-- A normalized actual cover yields one closed lifted boundary arc for
every cell that touches the unit circle, with representatives of every
boundary point owned by that cell.  The cap premise is a real scalar bound,
not a geometric partition certificate. -/
theorem single_boundary_arc
    {n : ℕ} {centers : Fin n → Point} {r η : ℝ}
    (h : NormalizedCover centers r) (hηpos : 0 < η) (hηQuarter : η < 1/4)
    (hr : r < Real.sin (Real.pi * η))
    (i : Fin n) (hi : i ∈ unitBoundaryCells centers) :
    ∃ anchor lo upper, anchor ∈ Set.Icc (0 : ℝ) 1 ∧
      VoronoiCell centers i (boundaryPoint anchor) ∧ lo ≤ upper ∧
      upper - lo < η ∧ liftedCellTurns centers i anchor η = Set.Icc lo upper ∧
      ∀ p, sqNorm p = 1 → VoronoiCell centers i p →
        ∃ v ∈ Set.Icc lo upper, boundaryPoint v = p := by
  obtain ⟨anchor, lo, upper, hanchor, hcell, hle, hspan, heq, hrep⟩ :=
    boundaryCell_contact_lies_in_one_lifted_interval centers h.covering
      hηpos hηQuarter hr
      (fun j A C hA hC hjA hjC x hx => h.no_return j hA hC hjA hjC hx) i hi
  refine ⟨anchor, lo, upper, hanchor, hcell, hle, hspan, heq, ?_⟩
  intro p hp hpCell
  obtain ⟨u, hu, hup⟩ := exists_boundary_turn_param hp
  have huCell : VoronoiCell centers i (boundaryPoint u) := by
    rw [hup]
    exact hpCell
  obtain ⟨v, hv, hvu⟩ := hrep u hu huCell
  exact ⟨v, hv, hvu.trans hup⟩

/-- The universal short-arc regime needed by the 8-, 9-, and 10-disk
reductions follows directly from r < 1/2. -/
theorem single_boundary_arc_of_lt_half
    {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : NormalizedCover centers r) (hr : r < 1/2)
    (i : Fin n) (hi : i ∈ unitBoundaryCells centers) :
    ∃ anchor lo upper, anchor ∈ Set.Icc (0 : ℝ) 1 ∧
      VoronoiCell centers i (boundaryPoint anchor) ∧ lo ≤ upper ∧
      upper - lo < 1/6 ∧
      liftedCellTurns centers i anchor (1/6) = Set.Icc lo upper ∧
      ∀ p, sqNorm p = 1 → VoronoiCell centers i p →
        ∃ v ∈ Set.Icc lo upper, boundaryPoint v = p := by
  apply single_boundary_arc h (by norm_num) (by norm_num) ?_ i hi
  simpa only [show Real.pi * (1/6 : ℝ) = Real.pi/6 by ring,
    Real.sin_pi_div_six] using hr

end
end DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryArc

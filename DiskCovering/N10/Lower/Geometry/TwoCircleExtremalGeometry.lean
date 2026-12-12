module

public import DiskCovering.N10.Lower.Geometry.TwoCircleCompactMaximum

@[expose] public section

/-!
Actual geometry at the compact maximum of two circle
footprints. A strict overlap is excluded by explicit endpoint continuation,
not by a differentiability assertion. Every maximal nontrivial span therefore
has a representative whose two positive footprint pieces touch on the unit
circle. The outer endpoints and contact point are proved to lie on the
respective physical circles.
-/

namespace DiskCovering.N10.Lower.Geometry.TwoCircleExtremalGeometry
open DiskCovering.Geometry.Basic (dot length sqDist_eq sqNorm sqNorm_eq_zero_iff vadd vsmul vsub)

open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Circle.CircleCenterBranch DiskCovering.Geometry.Circle.CircleArcConvexity
open DiskCovering.N10.Lower.Geometry.TwoCircleCompactMaximum DiskCovering.Geometry.Wheel.TwoDiskArcCalculus
noncomputable section

def Maximal (p : Point) (r : ℝ) (S : Config) : Prop :=
  ∀ T : Config, Valid p r T → width T ≤ width S

theorem maximal_of_same_width {p : Point} {r : ℝ} {S T : Config}
    (hmax : Maximal p r S) (hw : width T = width S) : Maximal p r T := by
  intro U hU
  rw [hw]
  exact hmax U hU

theorem normalized_point_inside {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    sqNorm (t,0) < 1 := by dsimp [sqNorm]; nlinarith

theorem angle_interior_of_covered {c : Point} {t r a : ℝ}
    (_ht0 : 0 < t) (hr0 : 0 ≤ r) (hrhalf : r < 1/2)
    (ha : a ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2))
    (hp : sqDist (t,0) c = r^2) (hA : sqDist (unitPoint a) c ≤ r^2) :
    a ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) := by
  have hd := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hp.le hA
  have hproj := DiskCovering.Geometry.Wheel.RelativeBoundaryAngle.projection_pos_of_close
    (p := (t,0)) (Q := a) hr0 hrhalf hd
  have hpositive : 0 < t*Real.cos a := by
    simpa only [unitPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,dot,one_mul,mul_zero,zero_mul,add_zero,mul_comm] using hproj
  constructor
  · by_contra! hbad
    have heq : a = -(Real.pi/2) := le_antisymm hbad ha.1
    rw [heq,Real.cos_neg,Real.cos_pi_div_two,mul_zero] at hpositive
    linarith
  · by_contra! hbad
    have heq : a = Real.pi/2 := le_antisymm ha.2 hbad
    rw [heq,Real.cos_pi_div_two,mul_zero] at hpositive
    linarith

theorem valid_endpoint_interior {t r : ℝ} {S : Config}
    (ht0 : 0 < t) (hr0 : 0 ≤ r) (hrhalf : r < 1/2) (hS : Valid (t,0) r S) :
    -(Real.pi/2) < S.lo ∧ S.hi < Real.pi/2 := by
  have hlo := angle_interior_of_covered ht0 hr0 hrhalf
    ⟨hS.lo_lower,hS.lo_join.trans (hS.join_hi.trans hS.hi_upper)⟩
    hS.point_left hS.endpoint_left
  have hhi := angle_interior_of_covered ht0 hr0 hrhalf
    ⟨hS.lo_lower.trans (hS.lo_join.trans hS.join_hi),hS.hi_upper⟩
    hS.point_right hS.endpoint_right
  exact ⟨hlo.1,hhi.2⟩

theorem maximal_endpoint_equalities {t r : ℝ} {S : Config}
    (ht0 : 0 < t) (hr0 : 0 ≤ r) (hrhalf : r < 1/2)
    (hS : Valid (t,0) r S) (hmax : Maximal (t,0) r S) :
    sqDist (unitPoint S.lo) S.left = r^2 ∧
      sqDist (unitPoint S.hi) S.right = r^2 := by
  obtain ⟨hlo,hhi⟩ := valid_endpoint_interior ht0 hr0 hrhalf hS
  constructor
  · apply le_antisymm hS.endpoint_left
    by_contra! hstrict
    obtain ⟨a,haLower,haLo,haDisk⟩ := exists_left_mem_open
      (open_disk_angles S.left r) hstrict hlo
    let T : Config := { S with lo := a }
    have hT : Valid (t,0) r T :=
      ⟨hS.point_left,hS.point_right,haLower.le,hS.hi_upper,
        haLo.le.trans hS.lo_join,hS.join_hi,haDisk.le,
        hS.join_left,hS.join_right,hS.endpoint_right⟩
    have hm := hmax T hT
    dsimp [width,T] at hm
    linarith
  · apply le_antisymm hS.endpoint_right
    by_contra! hstrict
    obtain ⟨b,hHiB,hbUpper,hbDisk⟩ := exists_right_mem_open
      (open_disk_angles S.right r) hstrict hhi
    let T : Config := { S with hi := b }
    have hT : Valid (t,0) r T :=
      ⟨hS.point_left,hS.point_right,hS.lo_lower,hbUpper.le,
        hS.lo_join,hS.join_hi.trans hHiB.le,hS.endpoint_left,
        hS.join_left,hS.join_right,hbDisk.le⟩
    have hm := hmax T hT
    dsimp [width,T] at hm
    linarith

theorem diameter_center {p A c : Point} {r : ℝ}
    (hp : sqDist p c = r^2) (hA : sqDist A c = r^2)
    (hdiam : sqDist A p = 4*r^2) : c = midpoint p A := by
  have hn := (circle_offset hp hA).2
  rw [hdiam] at hn
  have hz : sqNorm (vsub c (midpoint p A)) = 0 := by linarith
  have heq := (sqNorm_eq_zero_iff _).mp hz
  apply Prod.ext
  · exact sub_eq_zero.mp (congrArg Prod.fst heq)
  · exact sub_eq_zero.mp (congrArg Prod.snd heq)

theorem radial_midpoint_gap (t a : ℝ) :
    sqDist (unitPoint 0) (midpoint (t,0) (unitPoint a)) -
      sqDist (unitPoint a) (t,0)/4 = (1-t)*(1-Real.cos a) := by
  simp only [unitPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,Real.cos_zero,Real.sin_zero,one_mul]
  unfold sqDist DiskCovering.Geometry.Circle.CircleCenterBranch.midpoint vsmul vadd
  ring

/-- At a maximum, a shared strict interior unit point would force each
outer endpoint to be diametral with p. The two resulting circles miss the
radial unit point between the endpoints, contradicting actual arc coverage. -/
theorem no_common_strict_interior_at_maximum {t r : ℝ} {S : Config}
    (ht0 : 0 < t) (ht1 : t < 1) (hr0 : 0 < r) (hrhalf : r < 1/2)
    (hS : Valid (t,0) r S) (hmax : Maximal (t,0) r S)
    (hwidth : 0 < width S)
    (hjL : sqDist (unitPoint S.join) S.left < r^2)
    (hjR : sqDist (unitPoint S.join) S.right < r^2) : False := by
  have hpunit := normalized_point_inside ht0 ht1
  obtain ⟨hlo,hhi⟩ := valid_endpoint_interior ht0 hr0.le hrhalf hS
  obtain ⟨hAL,hBR⟩ := maximal_endpoint_equalities ht0 hr0.le hrhalf hS hmax
  have hlojoin : S.lo < S.join := by
    by_contra! hbad
    have heq : S.join = S.lo := le_antisymm hbad hS.lo_join
    rw [heq,hAL] at hjL
    linarith
  have hjoinhi : S.join < S.hi := by
    by_contra! hbad
    have heq : S.join = S.hi := le_antisymm hS.join_hi hbad
    rw [heq,hBR] at hjR
    linarith
  have hDleft : sqDist (unitPoint S.lo) (t,0) = 4*r^2 := by
    have hle := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hS.endpoint_left hS.point_left.le
    apply le_antisymm hle
    by_contra! hlt
    obtain ⟨hleft,_⟩ := two_sided_extension hpunit hS.point_left hAL hlt hjL hlo hlojoin
    obtain ⟨a,c,haLower,haLo,hpc,hac,hjc⟩ := hleft
    let T : Config := { S with left := c,lo := a }
    have hT : Valid (t,0) r T :=
      ⟨hpc,hS.point_right,haLower.le,hS.hi_upper,haLo.le.trans hS.lo_join,
        hS.join_hi,hac.le,hjc.le,hS.join_right,hS.endpoint_right⟩
    have hm := hmax T hT
    dsimp [width,T] at hm
    linarith
  have hDright : sqDist (unitPoint S.hi) (t,0) = 4*r^2 := by
    have hle := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hS.endpoint_right hS.point_right.le
    apply le_antisymm hle
    by_contra! hlt
    obtain ⟨_,hright⟩ := two_sided_extension hpunit hS.point_right hBR hlt hjR hjoinhi hhi
    obtain ⟨b,c,hHiB,hbUpper,hpc,hbc,hjc⟩ := hright
    let T : Config := { S with right := c,hi := b }
    have hT : Valid (t,0) r T :=
      ⟨hS.point_left,hpc,hS.lo_lower,hbUpper.le,hS.lo_join,
        hS.join_hi.trans hHiB.le,hS.endpoint_left,hS.join_left,hjc.le,hbc.le⟩
    have hm := hmax T hT
    dsimp [width,T] at hm
    linarith
  have hcenterL := diameter_center hS.point_left hAL hDleft
  have hcenterR := diameter_center hS.point_right hBR hDright
  have hdistFormula (a : ℝ) :
      sqDist (unitPoint a) (t,0) = 1+t^2-2*t*Real.cos a := by
    rw [sqDist_eq,unitPoint_sqNorm]
    simp only [sqNorm,dot,unitPoint,DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,one_mul,mul_zero,
      add_zero]
    ring
  have hcosEqual : Real.cos S.lo = Real.cos S.hi := by
    rw [hdistFormula] at hDleft hDright
    have heq : t*(Real.cos S.lo-Real.cos S.hi) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (ne_of_gt ht0))
  have hLoHi : S.lo < S.hi := sub_pos.mp hwidth
  have hLoNeg : S.lo < 0 := by
    by_contra! hnonneg
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hnonneg
      (show S.hi ≤ Real.pi by linarith [Real.pi_pos]) hLoHi
    linarith [hcosEqual]
  have hHiPos : 0 < S.hi := by
    by_contra! hnonpos
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi
      (show 0 ≤ -S.hi by linarith)
      (show -S.lo ≤ Real.pi by linarith [Real.pi_pos])
      (show -S.hi < -S.lo by linarith)
    rw [Real.cos_neg,Real.cos_neg] at hc
    linarith [hcosEqual]
  have hcosL : Real.cos S.lo < 1 := by
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by norm_num : (0 : ℝ) ≤ 0)
      (show -S.lo ≤ Real.pi by linarith [Real.pi_pos])
      (show 0 < -S.lo by linarith)
    simpa only [Real.cos_zero,Real.cos_neg] using hc
  have hcosR : Real.cos S.hi < 1 := by
    rw [← hcosEqual]
    exact hcosL
  have hmissL : r^2 < sqDist (unitPoint 0) S.left := by
    have hgap := radial_midpoint_gap t S.lo
    rw [← hcenterL,hDleft] at hgap
    have hpos := mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hcosL)
    linarith
  have hmissR : r^2 < sqDist (unitPoint 0) S.right := by
    have hgap := radial_midpoint_gap t S.hi
    rw [← hcenterR,hDright] at hgap
    have hpos := mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hcosR)
    linarith
  have hrsmall : r^2 < 1 := by nlinarith [hr0,hrhalf]
  by_cases hj : 0 ≤ S.join
  · have hcover := unit_arc_mem_disk hrsmall hLoNeg.le hj
      (show S.join-S.lo ≤ Real.pi by linarith [hS.join_hi])
      hS.endpoint_left hS.join_left
    exact (not_lt_of_ge hcover) hmissL
  · have hcover := unit_arc_mem_disk hrsmall (lt_of_not_ge hj).le hHiPos.le
      (show S.hi-S.join ≤ Real.pi by linarith [hS.lo_join])
      hS.join_right hS.endpoint_right
    exact (not_lt_of_ge hcover) hmissR

theorem maximal_pieces_positive {t r : ℝ} {S : Config}
    (ht0 : 0 < t) (ht1 : t < 1) (hr0 : 0 < r) (hrhalf : r < 1/2)
    (hS : Valid (t,0) r S) (hmax : Maximal (t,0) r S) (hwidth : 0 < width S) :
    S.lo < S.join ∧ S.join < S.hi := by
  obtain ⟨hlo,hhi⟩ := valid_endpoint_interior ht0 hr0.le hrhalf hS
  have hLoHi : S.lo < S.hi := sub_pos.mp hwidth
  have hspan : S.hi-S.lo < Real.pi := by linarith
  have hrsmall : r^2 < 1 := by nlinarith [hr0,hrhalf]
  constructor
  · by_contra! hbad
    have hj : S.join = S.lo := le_antisymm hbad hS.lo_join
    have hA : sqDist (unitPoint S.lo) S.right ≤ r^2 := by simpa only [hj] using hS.join_right
    have hmid := midpoint_strict hrsmall hLoHi hspan hA hS.endpoint_right
    let T : Config := ⟨S.right,S.right,S.lo,(S.lo+S.hi)/2,S.hi⟩
    have hT : Valid (t,0) r T :=
      ⟨hS.point_right,hS.point_right,hS.lo_lower,hS.hi_upper,
        by dsimp [T]; linarith,by dsimp [T]; linarith,
        hA,hmid.le,hmid.le,hS.endpoint_right⟩
    have hm : Maximal (t,0) r T := maximal_of_same_width hmax rfl
    exact no_common_strict_interior_at_maximum ht0 ht1 hr0 hrhalf hT hm hwidth hmid hmid
  · by_contra! hbad
    have hj : S.join = S.hi := le_antisymm hS.join_hi hbad
    have hB : sqDist (unitPoint S.hi) S.left ≤ r^2 := by simpa only [hj] using hS.join_left
    have hmid := midpoint_strict hrsmall hLoHi hspan hS.endpoint_left hB
    let T : Config := ⟨S.left,S.left,S.lo,(S.lo+S.hi)/2,S.hi⟩
    have hT : Valid (t,0) r T :=
      ⟨hS.point_left,hS.point_left,hS.lo_lower,hS.hi_upper,
        by dsimp [T]; linarith,by dsimp [T]; linarith,
        hS.endpoint_left,hmid.le,hmid.le,hB⟩
    have hm : Maximal (t,0) r T := maximal_of_same_width hmax rfl
    exact no_common_strict_interior_at_maximum ht0 ht1 hr0 hrhalf hT hm hwidth hmid hmid

/-- The contact equalities are derived. If one disk contains the join
strictly, shift it a little into the other positive piece; arc strictness
then supplies a common strict interior point, already excluded above. -/
theorem maximal_join_equalities {t r : ℝ} {S : Config}
    (ht0 : 0 < t) (ht1 : t < 1) (hr0 : 0 < r) (hrhalf : r < 1/2)
    (hS : Valid (t,0) r S) (hmax : Maximal (t,0) r S) (hwidth : 0 < width S) :
    sqDist (unitPoint S.join) S.left = r^2 ∧
      sqDist (unitPoint S.join) S.right = r^2 := by
  obtain ⟨hlo,hhi⟩ := valid_endpoint_interior ht0 hr0.le hrhalf hS
  obtain ⟨hlojoin,hjoinhi⟩ := maximal_pieces_positive ht0 ht1 hr0 hrhalf hS hmax hwidth
  have hrsmall : r^2 < 1 := by nlinarith [hr0,hrhalf]
  constructor
  · apply le_antisymm hS.join_left
    by_contra! hstrict
    obtain ⟨j,hjoinj,hjhi,hjL⟩ := exists_right_mem_open
      (open_disk_angles S.left r) hstrict hjoinhi
    have hjR := unit_arc_mem_disk_strict hrsmall hjoinj hjhi
      (show S.hi-S.join < Real.pi by linarith) hS.join_right hS.endpoint_right
    let T : Config := { S with join := j }
    have hT : Valid (t,0) r T :=
      ⟨hS.point_left,hS.point_right,hS.lo_lower,hS.hi_upper,
        hS.lo_join.trans hjoinj.le,hjhi.le,hS.endpoint_left,hjL.le,hjR.le,hS.endpoint_right⟩
    have hm : Maximal (t,0) r T := maximal_of_same_width hmax rfl
    exact no_common_strict_interior_at_maximum ht0 ht1 hr0 hrhalf hT hm hwidth hjL hjR
  · apply le_antisymm hS.join_right
    by_contra! hstrict
    obtain ⟨j,hloj,hjjoin,hjR⟩ := exists_left_mem_open
      (open_disk_angles S.right r) hstrict hlojoin
    have hjL := unit_arc_mem_disk_strict hrsmall hloj hjjoin
      (show S.join-S.lo < Real.pi by linarith) hS.endpoint_left hS.join_left
    let T : Config := { S with join := j }
    have hT : Valid (t,0) r T :=
      ⟨hS.point_left,hS.point_right,hS.lo_lower,hS.hi_upper,
        hloj.le,hjjoin.le.trans hS.join_hi,hS.endpoint_left,hjL.le,hjR.le,hS.endpoint_right⟩
    have hm : Maximal (t,0) r T := maximal_of_same_width hmax rfl
    exact no_common_strict_interior_at_maximum ht0 ht1 hr0 hrhalf hT hm hwidth hjL hjR

/-- Complete two-circle h bound in the principal frame. The compact maximum,
its touching property and the view-angle comparison are all proved in the
dependency chain. The input consists solely of the actual two circles and
their endpoint containments in one genuine half-turn. -/
theorem height_le_length_principal {t r : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hr0 : 0 < r) (hrhalf : r < 1/2)
    (initial : Config) (hinitial : Valid (t,0) r initial)
    (hwidth : 0 < width initial) : height r (width initial) ≤ t := by
  obtain ⟨S,hS,hmax⟩ := exists_maximum hr0.le initial hinitial
  have hinitialMax := hmax initial hinitial
  have hSwidth : 0 < width S := hwidth.trans_le hinitialMax
  obtain ⟨hlo,hhi⟩ := valid_endpoint_interior ht0 hr0.le hrhalf hS
  obtain ⟨hlojoin,hjoinhi⟩ := maximal_pieces_positive ht0 ht1 hr0 hrhalf hS hmax hSwidth
  obtain ⟨hAL,hBR⟩ := maximal_endpoint_equalities ht0 hr0.le hrhalf hS hmax
  obtain ⟨hJL,hJR⟩ := maximal_join_equalities ht0 ht1 hr0 hrhalf hS hmax hSwidth
  have hxmax : S.join-S.lo ≤ 2*Real.arcsin r := short_arc_length_le
    hr0.le (by linarith) hS.lo_join (by linarith) hS.endpoint_left hS.join_left
  have hymax : S.hi-S.join ≤ 2*Real.arcsin r := short_arc_length_le
    hr0.le (by linarith) hS.join_hi (by linarith) hS.join_right hS.endpoint_right
  have hpunit := normalized_point_inside ht0 ht1
  have hlength : length (t,0) = t := by
    simp [length, sqNorm, Real.sqrt_sq_eq_abs, abs_of_pos ht0]
  have hjoinId : S.lo+(S.join-S.lo) = S.join := by ring
  have hhiId : S.lo+(S.join-S.lo)+(S.hi-S.join) = S.hi := by ring
  have hbound := DiskCovering.Geometry.Wheel.TouchingTwoDiskArc.height_le_length_of_longer_touching_pair
    (p := (t,0)) (cL := S.left) (cR := S.right)
    (Q := S.lo) (x := S.join-S.lo) (y := S.hi-S.join) (theta := width initial)
    hr0 hrhalf hwidth.le
    (by dsimp [width] at hinitialMax ⊢; linarith)
    (sub_pos.mpr hlojoin) (sub_pos.mpr hjoinhi) hxmax hymax hpunit
    hS.point_left hS.point_right hAL
    (by simpa only [hjoinId] using hJL)
    (by simpa only [hjoinId] using hJR)
    (by simpa only [hhiId] using hBR)
  simpa only [hlength] using hbound

end
end DiskCovering.N10.Lower.Geometry.TwoCircleExtremalGeometry

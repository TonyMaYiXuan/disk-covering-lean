module

public import DiskCovering.N29.Lower.Classification.NineDisk
public import DiskCovering.Geometry.Circle.HarmonicCapEnvelope
public import DiskCovering.Geometry.Basic.Projection

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.NineDisk
open Geometry.Basic (covers_radialProjection length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle radialProjection radialProjection_inUnitDisk sqNorm sqNorm_scale unitDisk_iff vsmul)
open Geometry.Radial (length_vsmul_nonneg)
open Geometry.Circle.HarmonicCircleMass Set Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

def outerAngle (t : ℝ) : ℝ :=
  Real.arccos ((t^2 + (5/2 : ℝ)^2 - 1) / (2*t*(5/2)))

/-- Half the outer arc plus half the source's weighted inner arc. -/
def joint (t s y : ℝ) : ℝ :=
  outerAngle t + capMass (-(12/5)) (12/5) t s y / 3

/-- The two branches evaluated by upper_bound in the original verifier.
The intervals use the physical disk radius 1. -/
def EndpointCap : Prop := ∀ t ∈ Icc (3/2 : ℝ) (5/2), ∀ s ∈ Icc (1 : ℝ) 2,
  |t-s| ≤ 1/2 → joint t s ((t-s)^2) ≤ 1/2 ∧ joint t s (1/4) ≤ 1/2

private theorem outer_le {t : ℝ} (ht : 0<t) : outerAngle t ≤ Real.arcsin (2/5 : ℝ) := by
  have he := Geometry.Circle.CircleDiskCapacity.width_scale (q := 5/2) (R := 2/5) (d := t)
    (by norm_num) (by norm_num) ht
  have he' : Geometry.Circle.CircleDiskCapacity.width 1 (2/5) (t*(2/5)) = Geometry.Circle.CircleDiskCapacity.capacity (5/2) t := by
    simpa only [show (5/2 : ℝ)*(2/5) = 1 by norm_num] using he
  have h := width_le (by norm_num : 0 ≤ (2/5 : ℝ)) (by norm_num)
    (show 0<t*(2/5) by positivity)
  rw [he'] at h
  change Real.arccos ((t^2+(5/2)^2-(1 : ℝ)^2)/(2*t*(5/2)))/Real.pi ≤ Real.arcsin (2/5)/Real.pi at h
  simpa [outerAngle] using (div_le_div_iff_of_pos_right Real.pi_pos).mp h

theorem joint_le (endpoint : EndpointCap) {S X : Point}
    (ht : length S ∈ Icc (3/2 : ℝ) (5/2)) (hx : length X ≤ 1/2) :
    joint (length S) (length (Geometry.Basic.vsub S X)) (sqNorm X) ≤ 1/2 := by
  let t := length S
  let s := length (Geometry.Basic.vsub S X)
  let x := length X
  have hpos : 0<t := by change 0 < length S; linarith [ht.1]
  have ht1 := length_vsub_triangle S X (0,0)
  rw [length_vsub_zero,length_vsub_zero] at ht1
  have hs1 := length_vsub_triangle S (0,0) X
  rw [length_vsub_zero,length_zero_vsub] at hs1
  have hminus : |t-s| ≤ x := abs_le.mpr ⟨by dsimp [t,s,x]; linarith,by dsimp [t,s,x]; linarith⟩
  have hs : 1 ≤ s := by dsimp [s]; linarith [ht.1]
  change joint t s (sqNorm X) ≤ _
  by_cases h2 : 2 ≤ s
  · rw [joint,capMass_zero h2]
    linarith [outer_le hpos,asin_upper7,Real.pi_lt_d20]
  · have hy : sqNorm X ∈ Icc ((t-s)^2) (1/4 : ℝ) := by
      rw [← length_sq X]
      change (t-s)^2 ≤ x^2 ∧ x^2 ≤ 1/4
      have hl := abs_le.mp hminus
      constructor
      · nlinarith only [mul_nonneg (show 0≤x-(t-s) by linarith [hl.2])
          (show 0≤x+(t-s) by linarith [hl.1])]
      · nlinarith only [mul_nonneg (show 0≤1/2-x by linarith) (show 0≤1/2+x by dsimp [x]; linarith [length_nonneg X])]
    obtain ⟨hlo,hhi⟩ := endpoint t ht s ⟨hs,le_of_not_ge h2⟩ (hminus.trans hx)
    unfold joint at hlo hhi ⊢
    have h := Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints
      (b := -(12/5)) (c := 12/5) (t := t) (bound := 3*(1/2 - outerAngle t))
      (by norm_num) (by linarith : 0<s) hy (by linarith) (by linarith)
    linarith

theorem footprint_radians {S X : Point} (hs : 0 < length (Geometry.Basic.vsub S X))
    (θ : ℝ) (hd : sqDist (Geometry.Basic.vadd X (Geometry.Wheel.RelativeBoundaryAngle.unitPoint θ)) S ≤ 1) :
    ∃ k : ℤ, |θ - (Geometry.CentralPatch.DiskRayCone.phase (Geometry.Basic.vsub S X) + (k : ℝ)*(2*Real.pi))| ≤
      Real.arccos (length (Geometry.Basic.vsub S X)/2) := by
  let D := Geometry.Basic.vsub S X
  have hp : vsmul 1 (Geometry.UnitDiskVoronoi.boundaryPoint (θ/(2*Real.pi))) =
      Geometry.Wheel.RelativeBoundaryAngle.unitPoint θ := by
    have hθ : 2*Real.pi*(θ/(2*Real.pi))=θ := by field_simp [Real.pi_ne_zero]
    simp [Geometry.UnitDiskVoronoi.boundaryPoint,Geometry.Wheel.RelativeBoundaryAngle.unitPoint,
      Geometry.Wheel.PolarChordDistance.polarPoint,vsmul,hθ]
  have hdis : sqDist (vsmul 1 (Geometry.UnitDiskVoronoi.boundaryPoint (θ/(2*Real.pi)))) D ≤ (1 : ℝ)^2 := by
    have translated : sqDist (Geometry.Wheel.RelativeBoundaryAngle.unitPoint θ) D =
        sqDist (Geometry.Basic.vadd X (Geometry.Wheel.RelativeBoundaryAngle.unitPoint θ)) S := by
      dsimp [D, sqDist, Geometry.Basic.vsub, Geometry.Basic.vadd]
      ring
    rw [hp, translated, one_pow]
    exact hd
  obtain ⟨k,hk⟩ := Geometry.Circle.CircleDiskCapacity.disk_footprint (by norm_num : (0 : ℝ)<1) hs hdis
  have heq : (length D ^2 + 1^2 - 1^2)/(2*length D*1) = length D/2 := by
    field_simp [show length D ≠ 0 from hs.ne']; ring
  change |θ/(2*Real.pi)-Geometry.CentralPatch.DiskRayCone.phase D/(2*Real.pi)-(k : ℝ)| ≤
    Real.arccos ((length D ^2 + 1^2 - 1^2)/(2*length D*1))/Real.pi/2 at hk
  rw [heq] at hk
  have hπ : 0 < 2*Real.pi := by positivity
  have he : θ - (Geometry.CentralPatch.DiskRayCone.phase D + (k : ℝ)*(2*Real.pi)) =
      (θ/(2*Real.pi)-Geometry.CentralPatch.DiskRayCone.phase D/(2*Real.pi)-(k : ℝ))*(2*Real.pi) := by
    field_simp [Real.pi_ne_zero]; ring
  refine ⟨k,?_⟩
  rw [he,abs_mul,abs_of_pos hπ]
  calc
    _ ≤ (Real.arccos (length D/2)/Real.pi/2)*(2*Real.pi) := mul_le_mul_of_nonneg_right hk hπ.le
    _ = Real.arccos (length D/2) := by field_simp [Real.pi_ne_zero]

private theorem inner_budget {ι : Type*} [Fintype ι] (S : ι → Point) (X : Point)
    (hx : length X ≤ 1/2) (hs : ∀ i,0 < length (Geometry.Basic.vsub (S i) X))
    (hc : ∀ u,sqNorm u = 1 → ∃ i,sqDist (Geometry.Basic.vadd X u) (S i) ≤ 1) :
    Real.pi ≤ ∑ i,capMass (-(12/5)) (12/5) (length (S i)) (length (Geometry.Basic.vsub (S i) X)) (sqNorm X) := by
  let phase (i : ι) := Geometry.CentralPatch.DiskRayCone.phase (Geometry.Basic.vsub (S i) X)
  let angle (i : ι) := Real.arccos (length (Geometry.Basic.vsub (S i) X)/2)
  let F := primitive (-(12/5)) (12/5) X
  have hx2 : sqNorm X ≤ (1/2 : ℝ)^2 := by
    rw [← length_sq]
    exact pow_le_pow_left₀ (length_nonneg X) hx 2
  have hm : Monotone F := primitive_monotone (by norm_num : (0:ℝ)<12/5)
    (by norm_num : (0:ℝ)≤1/2) hx2 (by norm_num [densityMinimum,minimumPoint,max_def,min_def])
  have he i : capMass (-(12/5)) (12/5) (length (S i)) (length (Geometry.Basic.vsub (S i) X)) (sqNorm X) =
      (F (phase i + angle i) - F (phase i - angle i))/2 := by
    by_cases h2 : length (Geometry.Basic.vsub (S i) X) ≤ 2
    · exact capMass_eq_halfMass (hs i) (Geometry.CentralPatch.DiskRayCone.phase_rep _ (hs i)) h2
    · have hzero : angle i = 0 := Real.arccos_of_one_le (by linarith)
      rw [capMass_zero (le_of_lt (lt_of_not_ge h2)),hzero]
      simp
  simp_rw [he]
  apply Geometry.Circle.WeightedCircularCaps.pi_le_sum_halfMass Finset.univ phase angle F hm (primitive_period _ _ _)
    (fun i _ => ⟨(Geometry.CentralPatch.DiskRayCone.phase_mem _).1,(Geometry.CentralPatch.DiskRayCone.phase_mem _).2.le⟩)
    (fun i _ => ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩)
  intro θ _ _
  obtain ⟨i,hi⟩ := hc _ (Geometry.Wheel.RelativeBoundaryAngle.unitPoint_sqNorm θ)
  exact ⟨i,Finset.mem_univ _,footprint_radians (hs i) θ hi⟩

/-- The endpoint bound is consumed for actual disks on the two actual
circles. Both sums use the same eight labels and the same translated center. -/
theorem obstruction_of_endpoint (endpoint : EndpointCap) : Obstruction := by
  rintro ⟨c0,h0⟩
  let c := fun i => radialProjection (c0 i)
  have hc : covers 9 c (2/5) := covers_radialProjection h0
  obtain ⟨j,H⟩ := two_circles hc
  let T := touches c (2/5)
  let S (i : T) := vsmul (5/2) (c i)
  let X := vsmul (5/2) (c j)
  have hx : length X ≤ 1/2 := by
    change length (vsmul _ _) ≤ _
    rw [length_vsmul_nonneg _ _ (by norm_num)]
    linarith [H.eccentricity]
  have ht (i : T) : length (S i) ∈ Icc (3/2 : ℝ) (5/2) := by
    have hmin := far hc.1 i.1 i.2
    have hnorm := (unitDisk_iff _).mp (radialProjection_inUnitDisk (c0 i))
    have hmax : length (c i) ≤ 1 := length_le_of_sq_le (by norm_num) (by simpa [c] using hnorm)
    dsimp [S]
    rw [length_vsmul_nonneg _ _ (by norm_num)]
    constructor <;> linarith
  have hs (i : T) : 0<length (Geometry.Basic.vsub (S i) X) := by
    have h := length_vsub_triangle (S i) X (0,0)
    rw [length_vsub_zero,length_vsub_zero] at h
    linarith [(ht i).1]
  have hout (p : Point) (hp : sqNorm p = (5/2 : ℝ)^2) :
      ∃ i : T,sqDist p (S i) ≤ (1 : ℝ)^2 := by
    have hp' : sqNorm (vsmul (2/5) p) = 1 := by rw [sqNorm_scale,hp]; norm_num
    obtain ⟨i,hi,hd⟩ := H.target_circle _ hp'
    refine ⟨⟨i,hi⟩,?_⟩
    have he : sqDist p (S ⟨i,hi⟩) = (5/2 : ℝ)^2*sqDist (vsmul (2/5) p) (c i) := by
      dsimp [S,sqDist,vsmul]; ring
    rw [he]
    linarith
  have hin (u : Point) (hu : sqNorm u = 1) : ∃ i : T,sqDist (Geometry.Basic.vadd X u) (S i) ≤ 1 := by
    obtain ⟨i,hi,hd⟩ := H.test_circle u hu
    refine ⟨⟨i,hi⟩,?_⟩
    have he : sqDist (Geometry.Basic.vadd X u) (S ⟨i,hi⟩) = (5/2 : ℝ)^2*sqDist
        (Geometry.Basic.vadd (c j) (vsmul (2/5) u)) (c i) := by dsimp [X,S,sqDist,Geometry.Basic.vadd,vsmul]; ring
    rw [he]
    linarith
  have h1 := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths S (5/2) 1 (by norm_num)
    (fun i => by linarith [(ht i).1]) hout
  have hangle (i : T) : Geometry.Circle.CircleDiskCapacity.width (5/2) 1 (length (S i)) =
      outerAngle (length (S i))/Real.pi := by simp [Geometry.Circle.CircleDiskCapacity.width,outerAngle]
  simp_rw [hangle] at h1
  rw [← Finset.sum_div] at h1
  have hsum := (le_div_iff₀ Real.pi_pos).mp h1
  have h2 := inner_budget S X hx hs hin
  have hu := Finset.sum_le_sum (s := (Finset.univ : Finset T))
    (fun i _ => joint_le endpoint (S := S i) (ht i) hx)
  have hcard : Fintype.card T = 8 := by simpa [T] using H.outside_count
  simp only [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,Nat.cast_ofNat] at hu
  unfold joint at hu
  rw [Finset.sum_add_distrib,← Finset.sum_div] at hu
  linarith [Real.pi_gt_three]

end
end DiskCovering.N29.Lower.Classification.NineDisk

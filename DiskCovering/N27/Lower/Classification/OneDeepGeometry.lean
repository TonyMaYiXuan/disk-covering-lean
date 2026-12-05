module

public import DiskCovering.N27.Lower.Classification.CircleEight
public import DiskCovering.Geometry.Wheel.PolarChordDistance

@[expose] public section

/-!
Actual one-deep geometry, in the original unit-disk scale.  The center is
the original root label, not a separately selected point.  Its eccentricity
and the complete shell responsibility for its U-circle follow from the
already proved autonomous cover by the original block disks.

This file does not assert the nine joint price inequalities used to exclude
the eighteen-owner branch.  It supplies their actual continuous premises.
-/
namespace DiskCovering.N27.Classification

namespace OneDeepGeometry

open TwoLayerBoundaryCount
noncomputable section

def innerTestRadius : ℝ := 1-4*upperRadius
def eccentricityBound : ℝ := 5*upperRadius-1
def tailRadius : ℝ := 1-upperRadius

theorem innerTestRadius_pos : 0 < innerTestRadius := by
  norm_num [innerTestRadius,upperRadius,upperRadiusQ]

theorem innerTestRadius_le_centralRadius : innerTestRadius ≤ centralRadius := by
  norm_num [innerTestRadius,centralRadius,upperRadius,upperRadiusQ]

theorem eccentricityBound_pos : 0 < eccentricityBound := by
  norm_num [eccentricityBound,upperRadius,upperRadiusQ]

theorem starCircle_inside_margin : eccentricityBound+upperRadius < centralRadius := by
  norm_num [eccentricityBound,centralRadius,upperRadius,upperRadiusQ]

theorem tail_separation : 2*upperRadius+eccentricityBound < tailRadius := by
  norm_num [tailRadius,eccentricityBound,upperRadius,upperRadiusQ]

/-- A disk containing the whole centered a-disk must pay the center
eccentricity in addition to a.  The opposite radial point is an actual
test point; no numerical or convexity oracle is used. -/
theorem center_bound_of_disk_containment {c : Point} {a r : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hcontain : ∀ p : Point, sqNorm p ≤ a^2 → sqDist p c ≤ r^2) :
    length c+a ≤ r := by
  by_cases hc : length c = 0
  · have hn : sqNorm c = 0 := by rw [← length_sq c,hc]; norm_num
    have hcz : c = (0,0) := by
      apply Prod.ext <;> dsimp [sqNorm] at hn ⊢
      · nlinarith [sq_nonneg c.2]
      · nlinarith [sq_nonneg c.1]
    have hp := hcontain (a,0) (by simp [sqNorm])
    rw [hcz] at hp
    simp [sqDist] at hp
    rw [hc,zero_add]
    nlinarith
  · have hcpos : 0 < length c := lt_of_le_of_ne (length_nonneg c) (Ne.symm hc)
    let p := vsmul (-(a/length c)) c
    have hpNorm : sqNorm p = a^2 := by
      dsimp [p]
      rw [sqNorm_scale,← length_sq c]
      field_simp [hc]

    have hpDist : sqDist p c = (length c+a)^2 := by
      calc
        _ = (-(a/length c)-1)^2*sqNorm c := by
          dsimp [p,vsmul,sqDist,sqNorm]
          ring
        _ = _ := by
          rw [← length_sq c]
          field_simp [hc]
          ring
    have hp := hcontain p hpNorm.le
    rw [hpDist] at hp
    nlinarith

end
end OneDeepGeometry

namespace ActualCompetitor

open UnitDiskVoronoi TwoLayerBoundaryCount CentralBarrier CentralPatchBarrier
open OneDeepGeometry
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

/-- The same original disks used by autonomous_block_cover, without any
change of scale or reindexing of their physical centers. -/
theorem original_block_covers_centralDisk :
    centralDisk centralRadius ⊆ diskUnion C.centers C.coveringRadius C.block := by
  let : NeZero C.siteCount := ⟨ne_of_gt C.prepared.positive⟩
  exact centralDisk_subset_original_disks C.cutData C.prepared.cover
    centralRadius_pos centralRadius_le_one C.central_margin C.shell_farther_than_radius

theorem oneDeep_blockDeep_eq (hdeep : C.blockDeep.card = 1) :
    C.blockDeep = {C.originLabel} := by
  classical
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hdeep
  have hroot := C.originLabel_mem_blockDeep
  rw [hj] at hroot
  have he := Finset.mem_singleton.mp hroot
  simpa only [← he] using hj

theorem oneDeep_block_member (hdeep : C.blockDeep.card = 1)
    {j : Fin C.siteCount} (hj : j ∈ C.block) :
    j ∈ C.interfaceShell ∨ j = C.originLabel := by
  classical
  by_cases hs : j ∈ shellSites C.centers
  · exact Or.inl (Finset.mem_inter.mpr ⟨hj,hs⟩)
  · right
    have hd : j ∈ C.blockDeep := Finset.mem_sdiff.mpr ⟨hj,hs⟩
    rw [C.oneDeep_blockDeep_eq hdeep] at hd
    exact Finset.mem_singleton.mp hd

theorem interfaceShell_radial_lower {j : Fin C.siteCount}
    (hj : j ∈ C.interfaceShell) : 1-3*C.coveringRadius ≤ length (C.centers j) :=
  shell_far C.prepared.cover (Finset.mem_inter.mp hj).2

/-- Every point of the entire closed test disk is covered by the unique
actual deep disk.  Original shell disks are too far away, including at
the test-circle endpoint because the actual radius is strictly below U. -/
theorem oneDeep_inner_disk (hdeep : C.blockDeep.card = 1)
    {p : Point} (hp : sqNorm p ≤ innerTestRadius^2) :
    sqDist p (C.centers C.originLabel) ≤ C.coveringRadius^2 := by
  have hpLen := length_le_of_sq_le innerTestRadius_pos.le hp
  have hpCentral : p ∈ centralDisk centralRadius := by
    change sqNorm p ≤ centralRadius^2
    have hL := innerTestRadius_le_centralRadius
    nlinarith [length_sq p,length_nonneg p,innerTestRadius_pos,centralRadius_pos]
  obtain ⟨j,hj,hdist⟩ := C.original_block_covers_centralDisk hpCentral
  rcases C.oneDeep_block_member hdeep hj with hs | rfl
  · exfalso
    have hfar := C.interfaceShell_radial_lower hs
    have hnear := length_le_radius_of_sqDist_le C.radius_nonneg hdist
    have htri := length_vsub_triangle (C.centers j) p (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (C.centers j) p] at htri
    dsimp [innerTestRadius] at hpLen
    linarith [C.below_upper]
  · exact hdist

/-- The original deep center has the paper's eccentricity bound.  In the
unit-disk scale e = 5U-1; strict radius slack even gives a strict bound. -/
theorem oneDeep_eccentricity_lt (hdeep : C.blockDeep.card = 1) :
    length (C.centers C.originLabel) < eccentricityBound := by
  have h := center_bound_of_disk_containment innerTestRadius_pos.le C.radius_nonneg
    (fun p hp => C.oneDeep_inner_disk hdeep hp)
  dsimp [innerTestRadius,eccentricityBound] at h ⊢
  linarith [C.below_upper]

theorem oneDeep_eccentricity (hdeep : C.blockDeep.card = 1) :
    length (C.centers C.originLabel) ≤ eccentricityBound :=
  (C.oneDeep_eccentricity_lt hdeep).le

/-- The whole U-circle around the one actual deep center is paid by the
original shell disks.  This does not assume that every shell label is a
Delaunay neighbor of that center. -/
theorem oneDeep_starCircle_covered (hdeep : C.blockDeep.card = 1)
    {p : Point} (hp : sqDist p (C.centers C.originLabel) = upperRadius^2) :
    ∃ j ∈ C.interfaceShell, sqDist p (C.centers j) ≤ C.coveringRadius^2 := by
  have hpdist : length (vsub p (C.centers C.originLabel)) ≤ upperRadius :=
    length_le_radius_of_sqDist_le upperRadius_pos.le hp.le
  have hpLen : length p < centralRadius := by
    have ht := length_vsub_triangle p (C.centers C.originLabel) (0,0)
    rw [length_vsub_zero,length_vsub_zero] at ht
    linarith [C.oneDeep_eccentricity hdeep,starCircle_inside_margin]
  have hpCentral : p ∈ centralDisk centralRadius := by
    change sqNorm p ≤ centralRadius^2
    nlinarith [length_sq p,length_nonneg p,centralRadius_pos]
  obtain ⟨j,hj,hdist⟩ := C.original_block_covers_centralDisk hpCentral
  rcases C.oneDeep_block_member hdeep hj with hs | he
  · exact ⟨j,hs,hdist⟩
  · rw [he,hp] at hdist
    nlinarith [C.radius_nonneg,C.below_upper,upperRadius_pos]

/-- A tail center has no intersection even with the enlarged U-disk
footprint on the actual deep U-circle.  Every nonnegative density therefore
has zero mass there; no separate numerical star-envelope premise is needed. -/
theorem oneDeep_starCircle_tail_disjoint (hdeep : C.blockDeep.card = 1)
    {s p : Point} (hs : tailRadius ≤ length s)
    (hp : sqDist p (C.centers C.originLabel) = upperRadius^2) :
    upperRadius^2 < sqDist p s := by
  have hfar : 2*upperRadius < length (vsub s (C.centers C.originLabel)) := by
    have ht := length_vsub_triangle s (C.centers C.originLabel) (0,0)
    rw [length_vsub_zero,length_vsub_zero] at ht
    linarith [C.oneDeep_eccentricity hdeep,tail_separation]
  by_contra! hclose
  have hsp := length_le_radius_of_sqDist_le upperRadius_pos.le hclose
  have hpx := length_le_radius_of_sqDist_le upperRadius_pos.le hp.le
  have ht := length_vsub_triangle s p (C.centers C.originLabel)
  rw [length_vsub_swap s p] at ht
  linarith

/-- In the actual eighteen-owner branch the unique deep label follows
from the real center budget and the proved eight-shell bound. -/
theorem eighteen_oneDeep (howners : C.owners.card = 18) : C.blockDeep.card = 1 := by
  have hs := C.interfaceShell_ge_eight
  have hd := C.blockDeep_pos
  have hb := C.actual_four_part_budget
  omega

theorem eighteen_deep_eccentricity (howners : C.owners.card = 18) :
    length (C.centers C.originLabel) < eccentricityBound :=
  C.oneDeep_eccentricity_lt (C.eighteen_oneDeep howners)

theorem eighteen_starCircle_covered (howners : C.owners.card = 18)
    {p : Point} (hp : sqDist p (C.centers C.originLabel) = upperRadius^2) :
    ∃ j ∈ C.interfaceShell, sqDist p (C.centers j) ≤ C.coveringRadius^2 :=
  C.oneDeep_starCircle_covered (C.eighteen_oneDeep howners) hp

end
end ActualCompetitor





end DiskCovering.N27.Classification

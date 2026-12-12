module

public import DiskCovering.N29.Lower.Classification.WeakDiagram
public import DiskCovering.Geometry.UnitDiskVoronoi.FaceSides

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (cross dot sqDist_pos sqNorm vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

/-- The circumradius identity after clearing denominators. The equal-distance
hypotheses suffice even before the determinant is known to be nonzero. -/
theorem empty_circle_identity {o a b c : Point} (hb : sqDist o a = sqDist o b)
    (hc : sqDist o a = sqDist o c) :
    4 * (cross (vsub b a) (vsub c a))^2 * sqDist o a = sqDist a b * sqDist a c * sqDist b c := by
  let u := vsub b a
  let v := vsub c a
  let w := vsub o a
  have hu : 2*dot w u = sqNorm u := by
    dsimp [u,w,vsub,dot,sqNorm,sqDist] at hb ⊢
    linarith only [hb]
  have hv : 2*dot w v = sqNorm v := by
    dsimp [v,w,vsub,dot,sqNorm,sqDist] at hc ⊢
    linarith only [hc]
  have algebra : 4*(cross u v)^2*sqNorm w =
      sqNorm u*(2*dot w v)^2 + sqNorm v*(2*dot w u)^2 -
      2*dot u v*(2*dot w u)*(2*dot w v) := by
    dsimp [cross,sqNorm,dot]
    ring
  change 4*(cross u v)^2*sqNorm w = _
  rw [algebra,hu,hv]
  dsimp [u,v,vsub,sqNorm,sqDist,dot]
  ring

/-- The witnesses are on the original sites. A cocircular fourth site may tie.
Three distinct vertices with one common empty-circle witness cannot collapse
to a zero-area face in the limit. -/
theorem Recurs.physical_triangle {M n : ℕ} {d : Fin n → Point} {r : ℝ}
    {mark : Fin n → Rim} {K : DiagramLabels n}
    (hm : CappedMinimum M n r d) (freq : Recurs d mark r K) {f : Finset (Fin n)}
    (hf : f ∈ K.1) {i j k : Fin n} (hi : i ∈ f) (hj : j ∈ f) (hk : k ∈ f)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ o, inUnitDisk o ∧ (∀ t ∈ f, VoronoiCell d t o) ∧
      sqDist o (d i) = sqDist o (d j) ∧ sqDist o (d i) = sqDist o (d k) ∧
      sqDist o (d i) ≤ r^2 ∧ cross (vsub (d j) (d i)) (vsub (d k) (d i)) ≠ 0 := by
  obtain ⟨_,o,ho,hn⟩ := freq.face_incidences hf
  have hcell t ht : VoronoiCell d t o := ⟨ho,hn t ht⟩
  have eq1 := le_antisymm (hn i hi j) (hn j hj i)
  have eq2 := le_antisymm (hn i hi k) (hn k hk i)
  refine ⟨o,ho,hcell,eq1,eq2,cell_distance_le hm.covering (hcell i hi),?_⟩
  intro hzero
  have h := empty_circle_identity eq1 eq2
  rw [hzero] at h
  have pos := mul_pos (mul_pos (sqDist_pos (hm.distinct.ne hij)) (sqDist_pos (hm.distinct.ne hik)))
    (sqDist_pos (hm.distinct.ne hjk))
  linarith

/-- The original third vertices of two adjacent retained triangles are strictly
on opposite sides even if four sites tie at one empty circle. -/
theorem Recurs.original_opposite {M n : ℕ} {d : Fin n → Point} {r : ℝ}
    {mark : Fin n → Rim} {K : DiagramLabels n} (hm : CappedMinimum M n r d)
    (freq : Recurs d mark r K) {f g : Finset (Fin n)} (hf : f ∈ K.1) (hg : g ∈ K.1)
    (hfg : f ≠ g) {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hil : i ≠ l) (hjl : j ≠ l) (hi : i ∈ f) (hj : j ∈ f) (hk : k ∈ f)
    (hi' : i ∈ g) (hj' : j ∈ g) (hl : l ∈ g) :
    cross (vsub (d j) (d i)) (vsub (d k) (d i)) *
      cross (vsub (d j) (d i)) (vsub (d l) (d i)) < 0 := by
  let side (e : Fin n → Point) (v : Fin n) := cross (vsub (e j) (e i)) (vsub (e v) (e i))
  have cont : Continuous (fun e : Fin n → Point => side e k * side e l) := by
    dsimp only [side]
    fun_prop [cross, vsub]
  have hlim : d ∈ {e | side e k * side e l ≤ 0} := by
    apply freq.at_original (isClosed_le cont continuous_const)
    intro e _ _ ha _ hfaces _
    have hGP := ha.normalized
    let F : VoronoiFace e := ⟨f,hfaces.symm ▸ hf⟩
    let G : VoronoiFace e := ⟨g,hfaces.symm ▸ hg⟩
    exact (Geometry.UnitDiskVoronoi.VoronoiFace.distinct_shared_pair_opposite hGP.distinct hGP.no_three_collinear
      hGP.no_four_cocircular hGP.no_boundary_circumcenter F G
      (fun eq => hfg (congrArg Subtype.val eq)) hij hik hjk hil hjl hi hj hk hi' hj' hl).le
  obtain ⟨_,_,_,_,_,_,hn₁⟩ := freq.physical_triangle hm hf hi hj hk hij hik hjk
  obtain ⟨_,_,_,_,_,_,hn₂⟩ := freq.physical_triangle hm hg hi' hj' hl hij hil hjl
  exact lt_of_le_of_ne hlim (mul_ne_zero hn₁ hn₂)

theorem rimPairs_image_eq_boundaryEdges {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c) :
    (rimPairs C).image (fun ij => ({ij.1, ij.2} : Finset (Fin n))) = (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) := by
  ext e
  simp only [rimPairs, Finset.image_image, Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges, Finset.mem_image,
    Function.comp_apply, Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge]

/-- The stabilized face labels retain one incident triangle at every rim edge
and two at each interior edge. Both sets are computed on the same labels. -/
theorem Recurs.edge_incidence {n : ℕ} {d : Fin n → Point} {r : ℝ}
    {mark : Fin n → Rim} {K : DiagramLabels n} (freq : Recurs d mark r K)
    {e f : Finset (Fin n)} (hf : f ∈ K.1) (hef : e ⊆ f) (hcard : e.card = 2) :
    (K.1.filter (fun g => e ⊆ g)).card =
      if e ∈ K.2.image (fun ij => ({ij.1,ij.2} : Finset (Fin n))) then 1 else 2 := by
  classical
  obtain ⟨_,_,_,c,C,ha,hh,hfaces,hpairs⟩ := freq 1 (by norm_num)
  obtain ⟨_,p,hp⟩ := (mem_voronoiFaces_iff c f).mp (hfaces.symm ▸ hf)
  have hedge := (mem_voronoiEdges_iff c e).mpr ⟨hcard,p,fun i hi => hp i (hef hi)⟩
  simpa only [← hfaces,← hpairs,rimPairs_image_eq_boundaryEdges C] using (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.face_incidence C) ha.normalized hh e hedge

/-- One common stabilized family carries the face count, all original weak
nearest incidences and all ordered boundary pair witnesses simultaneously. -/
structure OriginalIncidences {n : ℕ} (d : Fin n → Point) (mark : Fin n → Rim) (r : ℝ)
    (K : DiagramLabels n) : Prop where
  recurs : Recurs d mark r K
  face_count : K.1.card + (positiveOwners d).card + 2 = 2*n
  faces : ∀ f ∈ K.1, f.card = 3 ∧ CommonIn {p | inUnitDisk p} f d
  rim : ∀ ij ∈ K.2, CommonIn {p | sqNorm p = 1} {ij.1,ij.2} d

theorem exists_original_incidences {M n : ℕ} {d : Fin n → Point} {r : ℝ}
    (hm : CappedMinimum M n r d) (hr : r < 1/4) (mark : Fin n → Rim) :
    ∃ K : DiagramLabels n, OriginalIncidences d mark r K := by
  obtain ⟨K,h⟩ := fixed_labels hm hr mark
  exact ⟨K,h,h.face_count,fun _ hf => h.face_incidences hf,fun _ hp => h.rim_incidences hp⟩

end DiskCovering.N29.Lower.Classification

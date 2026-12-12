module

public import DiskCovering.N25.Lower.Classification.LayerQuota
public import DiskCovering.N25.Lower.Geometry.OuterNeighborCount

@[expose] public section

/-! The outer-to-shell quota on the unchanged physical adjacency graph. -/

namespace DiskCovering.N25.Lower.Classification
open Root (radius_lt_upper)
open DiskCovering.Geometry.Radial (length_vsmul_nonneg sqDist_swap sqDist_vsmul)
open DiskCovering.Geometry.Basic (Rotation length length_sq sqNorm vsmul)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

theorem outer_ratio_constants :
    centralRatio≤23/50 ∧
      2*AngularCaps.upper≤(63/100)*(1-AngularCaps.upper) := by decide +kernel

theorem Prepared25.scaled_adjacent_close {ρ : ℝ} (C : Prepared25 ρ)
    {i j : Fin C.m} (hij : VoronoiAdjacent C.center i j) :
    sqDist (vsmul (1/(centralRadius : ℝ)) (C.center i))
      (vsmul (1/(centralRadius : ℝ)) (C.center j))≤4*(centralRatio : ℝ)^2 := by
  have hU : ρ<(AngularCaps.upper : ℝ) :=
    C.radius_lt.trans (by simpa [AngularCaps.upper] using radius_lt_upper)
  obtain ⟨_,x,hxi,hxj⟩ := hij
  have hix : sqDist (C.center i) x≤ρ^2 := by
    simpa only [sqDist_swap] using cell_distance_le C.cover hxi
  have hjx : sqDist (C.center j) x≤ρ^2 := by
    simpa only [sqDist_swap] using cell_distance_le C.cover hxj
  have hraw := DiskCovering.Geometry.Circle.CircleSampleCount.same_disk_distance hix hjx
  rw [sqDist_vsmul]
  have hupper : sqDist (C.center i) (C.center j)≤4*(AngularCaps.upper : ℝ)^2 := by
    nlinarith [C.cover.1]
  have hscaled := mul_le_mul_of_nonneg_left hupper (sq_nonneg (1/(centralRadius : ℝ)))
  have he : (1/(centralRadius : ℝ))^2*(4*(AngularCaps.upper : ℝ)^2)=
      4*(centralRatio : ℝ)^2 := by
    simp [centralRatio,div_eq_mul_inv]
    ring
  rwa [he] at hscaled

/-- This form applies to any specified set of original shell labels which
covers the projected central circle, in particular the central block. -/
theorem Prepared25.outer_quota_of_circle_cover {ρ : ℝ} (C : Prepared25 ρ)
    (S : Finset (Fin C.m))
    (hcover : ∀ x : Point, sqNorm x=1 →
      ∃ i∈S, sqDist x (projectedSite C i)≤(centralRatio : ℝ)^2)
    {o : Fin C.m} (ho : o∈unitBoundaryCells C.center) :
    (S.filter (VoronoiAdjacent C.center o)).card+5≤S.card := by
  classical
  let raw : Fin C.m → Point := fun i => vsmul (1/(centralRadius : ℝ)) (C.center i)
  let d := length (raw o)
  have hL : (0 : ℝ)<(centralRadius : ℝ) := by exact_mod_cast central_constants.1
  have hU : ρ<(AngularCaps.upper : ℝ) :=
    C.radius_lt.trans (by simpa [AngularCaps.upper] using radius_lt_upper)
  have hU1 : (AngularCaps.upper : ℝ)<1 := by norm_num [AngularCaps.upper]
  have hfar := boundary_center_far C.cover ho
  have hlen : 0<length (C.center o) := by linarith
  have hdEq : d=length (C.center o)/(centralRadius : ℝ) := by
    dsimp [d,raw]
    rw [length_vsmul_nonneg _ _ (by positivity)]
    ring
  have hd : 0<d := by rw [hdEq]; exact div_pos hlen hL
  have hnorm : 0<sqNorm (raw o) := by
    have hs := length_sq (raw o)
    change d^2=sqNorm (raw o) at hs
    nlinarith
  let q := DiskCovering.Geometry.Basic.Rotation.align (raw o) hnorm
  have haxis : q.apply (raw o)=(d,0) := DiskCovering.Geometry.Basic.Rotation.align_axis (raw o) hnorm
  have hcrit : 2*(AngularCaps.upper : ℝ)≤(63/100)*(1-(AngularCaps.upper : ℝ)) := by
    norm_num [AngularCaps.upper]
  have hlenBound : 2*(AngularCaps.upper : ℝ)≤(63/100)*length (C.center o) := by
    linarith
  have hratio : 2*(centralRatio : ℝ)≤(63/100)*d := by
    have hdiv := div_le_div_of_nonneg_right hlenBound hL.le
    rw [hdEq]
    simpa [centralRatio,mul_div_assoc,div_eq_mul_inv,mul_assoc] using hdiv
  have hfive : 5≤(S.filter fun i => ¬VoronoiAdjacent C.center o i).card := by
    apply DiskCovering.N25.Lower.Geometry.OuterNeighborCount.five_non_neighbors S raw (VoronoiAdjacent C.center o) q
      hd central_ratio_conditions.1.le
      (by norm_num [centralRatio, centralRadius, AngularCaps.upper])
      central_ratio_conditions.2.2.1
    · simpa only [projectedSite,raw] using hcover
    · intro i hi hoi
      have hclose := C.scaled_adjacent_close hoi
      have hrot := q.sqDist_apply (raw i) (raw o)
      rw [haxis] at hrot
      have hraw : sqDist (raw i) (raw o)≤4*(centralRatio : ℝ)^2 := by
        simpa only [raw,sqDist_swap] using hclose
      rw [hrot]
      have hpos := central_ratio_conditions.1
      nlinarith
  let N := S.filter (VoronoiAdjacent C.center o)
  have hsplit : (S.filter fun i => ¬VoronoiAdjacent C.center o i)=S\N := by
    ext i
    simp only [N, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hsplit] at hfive
  have hcard := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
    (VoronoiAdjacent C.center o) S)
  change N.card+5≤S.card
  change (S\N).card+N.card=S.card at hcard
  omega

theorem Prepared25.outer_neighbor_quota {ρ : ℝ} (C : Prepared25 ρ)
    {o : Fin C.m} (ho : o∈unitBoundaryCells C.center) :
    ((shellSites C.center).filter (VoronoiAdjacent C.center o)).card+5≤
      (shellSites C.center).card :=
  C.outer_quota_of_circle_cover (shellSites C.center) C.projected_shell_cover ho


end
end DiskCovering.N25.Lower.Classification

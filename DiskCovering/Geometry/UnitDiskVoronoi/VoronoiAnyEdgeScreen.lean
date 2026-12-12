module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiEdgeScreen
public import DiskCovering.Geometry.Radial.RadialFaceExtension

@[expose] public section

/-! A strict pair witness for EVERY actual edge, including owner-owner
edges. A triple witness can be moved along its pair edge; an existing
strict pair witness needs no movement. No nonowner premise is necessary. -/
namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiEdgeScreen

open Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
noncomputable section

theorem exists_strict_pair_witness {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {i j : Fin n} (hij : (siteGraph c).Adj i j) :
    ∃ w, VoronoiCell c i w ∧ VoronoiCell c j w ∧
      ∀ k, k ≠ i → k ≠ j → sqDist w (c i) < sqDist w (c k) := by
  classical
  obtain ⟨hne, p, hi, hj⟩ := hij
  by_cases ht : ∃ k, k ≠ i ∧ k ≠ j ∧ VoronoiCell c k p
  · obtain ⟨k, hki, hkj, hk⟩ := ht
    obtain ⟨q, hqp, hqi, hqj⟩ := Radial.UnitDiskVoronoi.RadialFaceExtension.triple_pair_has_second_shared_point
      h hne hkj.symm hki.symm hi hj hk
    obtain ⟨hwi, hwj, htwo⟩ := pair_shared_edge_strict_interior_has_exactly_two_owners
      c h.no_three_collinear hne hqp.symm hi hj hqi hqj
      (a := 1/2) (by norm_num) (by norm_num)
    refine ⟨_, hwi, hwj, fun l hli hlj => ?_⟩
    apply lt_of_le_of_ne (hwi.2 l)
    intro he
    have hwl : VoronoiCell c l _ := ⟨hwi.1, by
      intro m
      rw [← he]
      exact hwi.2 m⟩
    exact (htwo l hwl).elim hli hlj
  · refine ⟨p, hi, hj, fun k hki hkj => ?_⟩
    apply lt_of_le_of_ne (hi.2 k)
    intro he
    apply ht
    refine ⟨k, hki, hkj, hi.1, ?_⟩
    intro l
    rw [← he]
    exact hi.2 l

end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiEdgeScreen

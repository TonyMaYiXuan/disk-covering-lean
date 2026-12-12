module

public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree

@[expose] public section

/-! An interior Voronoi cell contained in its covering disk determines
a cover of every larger concentric circle by the equally enlarged disks
at its actual neighbors.  The radius of those neighbor disks is the
test-circle radius.  The assertion does not enlarge the claimed original
covering radius or assume that the original neighbor disks cover that circle. -/
namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNeighborCircle
open DiskCovering.Geometry.Basic (sqDist_pos sqNorm sqNorm_nonneg vadd vsmul vsub)
open CentralPatch.StarBoundaryCover
noncomputable section

theorem circle_covered_by_neighbors {n : ℕ} {centers : Fin n → Point}
    {r ρ : ℝ} (hc : covers n centers r) (hr : 0 ≤ r) (hρ : r < ρ)
    (hinjective : Function.Injective centers) {i : Fin n}
    (hiunit : inUnitDisk (centers i)) (hi : i ∉ unitBoundaryCells centers)
    {p : Point} (hp : sqDist p (centers i) = ρ ^ 2) :
    ∃ j, VoronoiAdjacent centers i j ∧ sqDist p (centers j) ≤ ρ ^ 2 := by
  classical
  let K : Set Point := {q | VoronoiCell centers i q}
  let γ : ℝ → Point := ray (centers i) p
  have hK : IsClosed K := voronoiCell_isClosed centers i
  have hγ : Continuous γ := ray_continuous _ _
  have h0 : γ 0 ∈ K := by
    change VoronoiCell centers i (ray (centers i) p 0)
    have he : ray (centers i) p 0 = centers i := by
      apply Prod.ext <;> simp [ray, vadd, vsmul]
    rw [he]
    refine ⟨hiunit, ?_⟩
    intro j
    simpa [sqDist, sqNorm, vsub] using sqNorm_nonneg (vsub (centers i) (centers j))
  have h1 : γ 1 ∉ K := by
    intro h
    have hdist := cell_distance_le hc h
    change sqDist (ray (centers i) p 1) (centers i) ≤ r ^ 2 at hdist
    rw [ray_one, hp] at hdist
    nlinarith
  let T : Set ℝ := Set.Icc 0 1 ∩ γ ⁻¹' K
  have hT : IsCompact T := isCompact_Icc.inter_right (hK.preimage hγ)
  have hzero : (0 : ℝ) ∈ T := ⟨by norm_num, h0⟩
  obtain ⟨t, ht, hmax⟩ := hT.exists_isMaxOn ⟨0, hzero⟩ continuousOn_id
  have hmax' : ∀ s ∈ T, s ≤ t := by
    simpa only [isMaxOn_iff, id_eq] using hmax
  have ht1 : t < 1 := by
    by_contra! h
    have he : t = 1 := le_antisymm ht.1.2 h
    exact h1 (he ▸ ht.2)
  have hfront : γ t ∈ frontier K := by
    refine ⟨?_, ?_⟩
    · rw [hK.closure_eq]
      exact ht.2
    · intro hint
      let V : Set ℝ := γ ⁻¹' interior K
      have hV : IsOpen V := isOpen_interior.preimage hγ
      obtain ⟨s, hts, hs1, hsV⟩ :=
        Circle.CircleArcConvexity.exists_right_mem_open hV hint ht1
      have hKs : γ s ∈ interior K := hsV
      have hsK : γ s ∈ K := interior_subset hKs
      have hsT : s ∈ T :=
        ⟨⟨ht.1.1.trans hts.le, hs1.le⟩, hsK⟩
      exact not_lt_of_ge (hmax' s hsT) hts
  obtain ⟨j, hj, htj⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.frontier_has_neighbor hi hfront
  have hij := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hj
  have hti : VoronoiCell centers i (γ t) := ht.2
  have heq : sqDist (γ t) (centers j) = sqDist (γ t) (centers i) :=
    le_antisymm (htj.2 i) (hti.2 j)
  have hid : sqDist (γ t) (centers j) - sqDist (γ t) (centers i) =
      t * (sqDist p (centers j) - sqDist p (centers i)) +
        (1 - t) * sqDist (centers i) (centers j) := by
    dsimp [γ, ray, sqDist, vadd, vsmul, vsub]
    ring
  have hdistpos : 0 < sqDist (centers i) (centers j) :=
    sqDist_pos (fun h => hij.1 (hinjective h))
  have htpos : 0 < t := by
    by_contra! h
    have he : t = 0 := le_antisymm h ht.1.1
    rw [heq, sub_self, he] at hid
    nlinarith
  have hnonneg : 0 ≤ (1 - t) * sqDist (centers i) (centers j) :=
    mul_nonneg (sub_nonneg.mpr ht.1.2) hdistpos.le
  refine ⟨j, hij, ?_⟩
  rw [heq, sub_self, hp] at hid
  nlinarith

end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNeighborCircle

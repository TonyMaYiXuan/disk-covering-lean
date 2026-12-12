module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
public import DiskCovering.N30.Lower.Classification.TwoFanSatellite.Filling

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanSatellite
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
noncomputable section

theorem closed_integral_zero_via_filling {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (_h : NormalizedCover c r) (Q : Finset (Fin n))
    (_hQI : Q ⊆ interiorSites c) (hfillPatch : Fills c Q)
    (w : Edge c → ZMod 2)
    (hface : ∀ f : VoronoiFace c, f.val ⊆ Q → ∑ e, w e * faceBoundary f e = 0)
    {x : Fin n} (p : (siteGraph c).Walk x x)
    (hpQ : ∀ z ∈ p.support, z ∈ Q) : integral w p = 0 := by
  obtain ⟨a, hfill, ha⟩ := hfillPatch (walkChain p)
    (closedWalk_cycle p) (walkChain_support Q p hpQ)
  unfold integral
  have hpoint (e : Edge c) : walkChain p e = ∑ f, a f * faceBoundary f e := by
    have hh := congrFun hfill e
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hh.symm
  simp_rw [hpoint, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro f hf
  by_cases hfQ : f.val ⊆ Q
  · have he : (∑ e : Edge c, w e * (a f * faceBoundary f e)) =
        a f * ∑ e : Edge c, w e * faceBoundary f e := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      ring
    rw [he, hface f hfQ, mul_zero]
  · simp [ha f hfQ]

end
end DiskCovering.N30.Lower.Classification.TwoFanSatellite

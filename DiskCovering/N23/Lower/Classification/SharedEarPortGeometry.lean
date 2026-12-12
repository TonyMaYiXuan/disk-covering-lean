module

public import DiskCovering.N23.Lower.Classification.SharedEarPhase
public import DiskCovering.N23.Lower.Geometry.SharedEarPort
public import DiskCovering.Geometry.Radial.BoundaryPathSpan

@[expose] public section

/-! Original shared-ear ports and original root-neighbor radial bounds.
This light interface has no terminal scalar or matrix certificate data. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U U_lt_quarter U_pos)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N23.Lower.Geometry.SharedEarPort DiskCovering.N23.Lower.Geometry.SharedEarShadow
open scoped Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

theorem original_spoke_bounds (hz : ShellNeighbors D S) (e : Spoke D S) :
    U < length (D.center e.val) ∧ length (D.center e.val) ≤ 3*U := by
  have hfar := DiskCovering.Geometry.CentralPatch.CentralBarrier.shell_far D.covering (Finset.mem_inter.mp (hz _ e.property)).2
  have hrod := DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length D.covering e.property
  have hnear := S.near
  have ht := length_vsub_triangle (D.center e.val) (D.center S.site) (0,0)
  rw [DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at ht
  change length (D.center S.site) ≤ D.rho at hnear
  rw [length_vsub_swap] at hrod
  exact ⟨by linarith only [hfar,D.rho_lt,U_lt_quarter],
    by linarith only [hrod,hnear,ht,D.rho_lt]⟩

def originalPort (hz : ShellNeighbors D S) (f : PatchFace D S) (j : Fin 2) : ℝ :=
  original (D.center (other f.val j)) (D.center (earVertex D S f))
    (D.witness (D.centralBoundary.outsideFace (portEdge D S hz f.val j)))
    (edgePhase D S f.val)

theorem port_original_rods (hz : ShellNeighbors D S) (f : PatchFace D S)
    (hf : ShortPatch D S hz f) (j : Fin 2) :
    sqDist (D.witness (D.centralBoundary.outsideFace (portEdge D S hz f.val j)))
        (D.center (other f.val j)) ≤ U^2 ∧
    sqDist (D.witness (D.centralBoundary.outsideFace (portEdge D S hz f.val j)))
        (D.center (earVertex D S f)) ≤ U^2 := by
  constructor
  · apply D.witness_rod_upper
    rw [D.support_face_vertices]
    rcases port_incident D S hz f.val j with h | h <;> rw [h] <;> simp
  · apply D.witness_rod_upper
    rw [D.support_face_vertices]
    rcases short_patch_port_endpoints D S hz f hf j with h | h
    · rw [h.2]
      simp
    · rw [h.1]
      simp

theorem original_ear_view (hz : ShellNeighbors D S) (f : PatchFace D S) :
    edgeView D S f.val ≤ originalPort D S hz f 0+originalPort D S hz f 1 := by
  have hphase := chord_phase_reorder D S f.val (0 : Fin 2) 1 (by decide)
  have hchord : edgeLength (D.center (other f.val 0)) (D.center (other f.val 1)) ≤
      2*U*Real.sin (Real.pi*edgePhase D S f.val) := by
    rw [hphase]
    field_simp [U_pos.ne']
    exact le_rfl
  exact DiskCovering.N23.Lower.Geometry.SharedEarPort.ear_view_bound (edgePhase_mem D S f.val)
    (original_spoke_bounds D S hz (endpoint D S f.val 0)).1
    (original_spoke_bounds D S hz (endpoint D S f.val 1)).1 hchord

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

module

public import DiskCovering.N23.Lower.Classification.CapEndpointGeometry
public import DiskCovering.N23.Lower.Classification.R1ThreeFanLens
public import DiskCovering.N23.Lower.Geometry.InternalOwnerLens

@[expose] public section

/-! An original consecutive owner pair supplies the two-circle lens.
Its first/last responsibility anchors, original common switch and one
actual OOI face witness are all kept in the original coordinates. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos gapCap)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section

variable (D : StrictVoronoiCover)

theorem b14_owner_lift_index (hB : D.B = 14) (o : Fin D.B) (k : ℕ) :
    D.ownerArcChart.index ((o.val+k : ℕ) : ℤ) = advance o k := by
  apply Fin.ext
  have h := D.ownerArcChart.index_val ((o.val+k : ℕ) : ℤ)
  change _ = ((finRotate D.B)^[k] o).val
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
  simp only [hB] at h ⊢
  omega

theorem b14_actual_owner_lift_gap (hB : D.B = 14) (o : Fin D.B) (k : ℕ) :
    D.actualOwnerLift ((o.val+(k+1) : ℕ) : ℤ) -
      D.actualOwnerLift ((o.val+k : ℕ) : ℤ) = (Energy.Analytic.RadialStrictVoronoiCover.arc D) (advance o k) := by
  have hi : ((o.val+(k+1) : ℕ) : ℤ) = ((o.val+k : ℕ) : ℤ)+1 := by push_cast; ring
  dsimp only [actualOwnerLift]
  rw [hi]
  have h := D.ownerArcChart.gap_eq ((o.val+k : ℕ) : ℤ)
  rw [D.b14_owner_lift_index hB] at h
  dsimp only [ownerArcChart,Energy.Analytic.RadialStrictVoronoiCover.arc] at h ⊢
  linarith only [h]

theorem original_owner_pair_lens (hB : D.B = 14) (o : Fin D.B)
    (f : D.Face) (s : Fin D.m)
    (h₀ : D.boundary.owner o ∈ f.val)
    (h₁ : D.boundary.owner (finRotate D.B o) ∈ f.val) (hs : s ∈ f.val)
    (hlarge : (gapCap : ℝ) ≤ (Energy.Analytic.RadialStrictVoronoiCover.arc D) o+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (finRotate D.B o)) :
    0 ≤ 1-(radialT U (((Energy.Analytic.RadialStrictVoronoiCover.arc D) o+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (finRotate D.B o))/2)*
      Real.sin (Real.pi*((Energy.Analytic.RadialStrictVoronoiCover.arc D) o+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (finRotate D.B o)-(gapCap : ℝ))))^2 ∧
    1/U-1-2*Real.sqrt (1-(radialT U (((Energy.Analytic.RadialStrictVoronoiCover.arc D) o+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (finRotate D.B o))/2)*
      Real.sin (Real.pi*((Energy.Analytic.RadialStrictVoronoiCover.arc D) o+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (finRotate D.B o)-(gapCap : ℝ))))^2) ≤
      length (D.center s)/U := by
  let lo := D.actualOwnerLift (o.val : ℤ)
  let hi := D.actualOwnerLift ((o.val+2 : ℕ) : ℤ)
  have hgap₀ := D.b14_actual_owner_lift_gap hB o 0
  have hgap₁ := D.b14_actual_owner_lift_gap hB o 1
  have hspan : hi-lo = (Energy.Analytic.RadialStrictVoronoiCover.arc D) o+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (finRotate D.B o) := by
    simp only [advance,Function.iterate_zero_apply,Function.iterate_one,
      Nat.add_zero,Nat.reduceAdd] at hgap₀ hgap₁
    dsimp only [lo,hi]
    linarith only [hgap₀,hgap₁]
  have hleftPoint : boundaryPoint lo = boundaryPoint (D.boundary.turns o.castSucc) := by
    rw [show lo = D.actualOwnerLift (o.val : ℤ) from rfl,
      D.actualOwnerLift_point,D.ownerArcChart.index_fin]
  have hrightPoint : boundaryPoint hi = D.boundary.switch (finRotate D.B o) := by
    rw [show hi = D.actualOwnerLift ((o.val+2 : ℕ) : ℤ) from rfl,
      D.actualOwnerLift_point,D.b14_owner_lift_index hB]
    have he : advance o 2 = finRotate D.B (finRotate D.B o) := rfl
    rw [he]
    simpa only [D.boundary.next_eq_finRotate] using
      (D.boundary.switch_eq_next_start (finRotate D.B o)).symm
  have hrU : D.rho^2 ≤ U^2 := by nlinarith [D.radius_nonneg,D.rho_lt,U_pos]
  have hleft : sqDist (boundaryPoint lo) (D.center (D.boundary.owner o)) ≤ U^2 := by
    rw [hleftPoint]
    exact (D.anchor_rods o).1.trans hrU
  have hright : sqDist (boundaryPoint hi)
      (D.center (D.boundary.owner (finRotate D.B o))) ≤ U^2 := by
    rw [hrightPoint]
    exact (cell_distance_le D.covering (D.boundary.switch_cells _).1).trans hrU
  have hQ₀ : sqDist (D.boundary.switch o) (D.center (D.boundary.owner o)) ≤ U^2 :=
    (cell_distance_le D.covering (D.boundary.switch_cells o).1).trans hrU
  have hQ₁ : sqDist (D.boundary.switch o)
      (D.center (D.boundary.owner (finRotate D.B o))) ≤ U^2 := by
    have h := (cell_distance_le D.covering (D.boundary.switch_cells o).2).trans hrU
    simpa only [D.boundary.next_eq_finRotate] using h
  exact DiskCovering.N23.Lower.Geometry.InternalOwnerLens.shallow_radius_lower
    (D.physical_arc o) (D.physical_arc (finRotate D.B o)) hspan hlarge hleft hright
    (D.owner_radius_lower o) (D.owner_radius_lower (finRotate D.B o))
    (D.boundary.switch_unit o) hQ₀ hQ₁
    (D.witness_rod_upper f h₀) (D.witness_rod_upper f h₁) (D.witness_rod_upper f hs)

def threeStepOwner (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i = 3) (k : Fin 4) : Fin D.B :=
  D.fanOwner hq i (Fin.cast (show 4 = D.fanLength i+1 by omega) k)

theorem threeStepOwner_next (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i = 3) (k : Fin 3) :
    D.threeStepOwner hq i hi k.succ =
      finRotate D.B (D.threeStepOwner hq i hi k.castSucc) := by
  dsimp only [threeStepOwner]
  rw [D.fanOwner_iterate hq hc (k:=Fin.cast _ k.succ),
    D.fanOwner_iterate hq hc (k:=Fin.cast _ k.castSucc)]
  change (finRotate D.B)^[k.val+1] (D.fanOwner hq i 0)=
    finRotate D.B ((finRotate D.B)^[k.val] (D.fanOwner hq i 0))
  exact Function.iterate_succ_apply' (finRotate D.B) k.val (D.fanOwner hq i 0)

def threeStepInternalArc (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i = 3) : ℝ :=
  (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.threeStepOwner hq i hi 1)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.threeStepOwner hq i hi 2)

theorem three_step_internal_lens (hB : D.B = 14)
    (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i = 3)
    (hlarge : (gapCap : ℝ) ≤ D.threeStepInternalArc hq i hi) :
    0 ≤ 1-(radialT U (D.threeStepInternalArc hq i hi/2)*
      Real.sin (Real.pi*(D.threeStepInternalArc hq i hi-(gapCap : ℝ))))^2 ∧
    1/U-1-2*Real.sqrt (1-(radialT U (D.threeStepInternalArc hq i hi/2)*
      Real.sin (Real.pi*(D.threeStepInternalArc hq i hi-(gapCap : ℝ))))^2) ≤
      length (D.center (D.centralBoundary.vertex i))/U := by
  let k : Fin (D.fanLength i) := ⟨1,by omega⟩
  have hnext : D.threeStepOwner hq i hi 2 = finRotate D.B (D.threeStepOwner hq i hi 1) :=
    D.threeStepOwner_next hq hc i hi (1 : Fin 3)
  have hvertices := D.fanFace_vertices hq i k
  have hfirst : D.fanOwner hq i k.castSucc = D.threeStepOwner hq i hi 1 := rfl
  have hsecond : D.fanOwner hq i k.succ = D.threeStepOwner hq i hi 2 := rfl
  rw [hfirst,hsecond] at hvertices
  have h := D.original_owner_pair_lens hB (D.threeStepOwner hq i hi 1)
    (D.fanFace i k) (D.centralBoundary.vertex i)
    (by rw [hvertices]; simp) (by rw [←hnext,hvertices]; simp)
    (by rw [hvertices]; simp)
    (by rw [←hnext]; exact hlarge)
  rw [←hnext] at h
  exact h

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover

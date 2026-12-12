module

public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialSupport
public import DiskCovering.N28.Lower.Minimality.ChainBoundary
public import DiskCovering.N28.Lower.Classification.AnnularReading

@[expose] public section

namespace DiskCovering.N28.Lower.B16.OwnerCaps.Radial
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length sqDist_eq vsmul)
open DiskCovering.N28.Lower.B16.OwnerCaps.Radial.Grid Geometry.Wheel.PolarChordDistance Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral DiskCovering.N28.Lower.Classification.OwnerJensen Energy.SupportCapacity.UnitCircleFootprint
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Geometry.Radial.BoundaryCenterWinding Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d}

def rad (C : BoundaryCycle d) (a : Fin C.count) := length (d (C.owner a))/upperRadius
theorem posrad (hn : NormalizedCover d upperRadius) (a : Fin C.count) : 343/100≤rad C a := by
  have ud : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  apply (le_div_iff₀ ud).mpr
  have b:=Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far hn.covering (C.owner_boundary a)
  linarith only [b,show (343/100)*upperRadius≤1-upperRadius by norm_num [upperRadius,upperRadiusQ]]
theorem polar_edge (hn : NormalizedCover d upperRadius) (a : Fin C.count) :
    ∃ u : ℝ,point (d (C.owner a))=polarPoint (rad C a) u ∧
      point (d (C.owner (C.next a)))=polarPoint (rad C (C.next a)) (u+delta C a) := by
  let p:=d (C.owner a)
  let q:=d (C.owner (C.next a))
  have high : upperRadius<1/2:=by norm_num [upperRadius,upperRadiusQ]
  have hr : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have hlen : 0<length p := (owner_bounds C hn hr high a).1
  obtain ⟨u,_,hu⟩:=Geometry.FiniteComplex.FiniteSectorPacking.exists_phase hlen
  have angle : Geometry.Basic.SignedAngle.value p q=delta C a := by
    dsimp [delta,edgeTurn,Geometry.Basic.SignedAngle.turn,p,q]; field_simp [Real.pi_ne_zero]
  have hq:=Geometry.Basic.SignedAngle.second_endpoint_phase (q:=q) hlen hu
  rw [angle] at hq
  have scale (x : Point) (t : ℝ) (h : x=polarPoint (length x) t) :
      point x=polarPoint (length x/upperRadius) t := by
    change vsmul upperRadius⁻¹ x=_
    conv_lhs => rw [h]
    dsimp [vsmul,polarPoint]; apply Prod.ext <;> ring
  exact ⟨u,scale p _ hu,scale q _ hq⟩

theorem pair_polar {p q : Point} {r s u v : ℝ} (hp : p=polarPoint r u) (hq : q=polarPoint s (u+v)) :
    cross p q=r*s*Real.sin v ∧ sqDist p q=(r-s)^2+4*r*s*(Real.sin (v/2))^2 := by
  rw [hp,hq,Geometry.FiniteComplex.FiniteSectorPacking.cross_polar,add_sub_cancel_left]
  refine ⟨rfl,?_⟩
  rw [sqDist_eq,sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint,add_sub_cancel_left]
  have angle:=Real.cos_two_mul (v/2)
  rw [show 2*(v/2)=v by ring] at angle
  nlinarith only [congrArg (fun t : ℝ => r*s*t) angle,
    congrArg (fun t : ℝ => r*s*t) (Real.sin_sq_add_cos_sq (v/2))]

theorem footprint_edge (hn : NormalizedCover d upperRadius) (j : Fin C.count) :
    delta C j≤halfAngle upperRadius (d (C.owner j))+halfAngle upperRadius (d (C.owner (C.next j))) := by
  have h:=edge_le_mean C hn (by norm_num [upperRadius,upperRadiusQ]) (by norm_num [upperRadius,upperRadiusQ]) j
  have e:=mul_le_mul_of_nonneg_left h (show 0≤2*Real.pi by positivity)
  unfold footprint share at e
  unfold delta
  convert e using 1
  field_simp [Real.pi_ne_zero]

theorem lens {u v y : Point} (hu : sqDist u y≤4) (hv : sqDist v y≤4) :
    sqDist u v≤16 ∧ 16*(faceArea u v y)^2≤sqDist u v*(16-sqDist u v) := by
  have id : 16*(faceArea u v y)^2+(sqDist u y-sqDist v y)^2=
      sqDist u v*(2*(sqDist u y+sqDist v y)-sqDist u v) := by dsimp [faceArea,cross,sqDist]; ring
  have z : 0 ≤ sqDist u v := by unfold sqDist; positivity
  have hi:=Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (r:=2) (c:=y)
    (by simpa only [show (2:ℝ)^2=4 by norm_num] using hu)
    (by simpa only [show (2:ℝ)^2=4 by norm_num] using hv)
  refine ⟨by linarith only [hi],?_⟩
  have m:=mul_le_mul_of_nonneg_left (show 2*(sqDist u y+sqDist v y)-sqDist u v≤16-sqDist u v by linarith only [hu,hv]) z
  linarith only [m,id,sq_nonneg (sqDist u y-sqDist v y)]

end
end DiskCovering.N28.Lower.B16.OwnerCaps.Radial

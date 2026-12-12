module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon
public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxShell

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarLedger
open Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} (D : RadialStrictVoronoiCover n Root.radius)
def side (v : Fin D.m) (f : D.Face) : ℝ :=
  if h:v∈f.val then (oppositeLength (⟨f,h⟩:IncidentFace D.center v)/upperRadius)^2 else 0

def line (v : Fin D.m) (a u b : ℝ) (f : D.Face) : ℝ :=
  if v∈f.val then a*angleAt v f+b*side D v f-u*area f upperRadius else 0

/-- The turn and all opposite squared sides belong to the same complete physical star.
A shell incident to exterior SOO triangles includes those triangles in this sum. -/
theorem whole (v : Fin D.m) (interior:v∈Q D) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key)
    (num:(neighbors D.center v).card=DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.degree k)
    (a u b : ℝ) (nonneg:0≤u) (budget:u*((DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.coefficient k:ℝ)/100000)≤b) :
    a*(2*Real.pi) ≤ ∑f:D.Face,line D v a u b f:=by
  let F:=B16.StarFaceGeometry.star D.center v
  have far:v∉unitBoundaryCells D.center:=mem_interiorSites.mp interior
  let pos:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have poly:=DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.physical D.normalizedCover far k num upperRadius pos
  have turns : (∑f∈F,angleAt v f)=2*Real.pi:=all_angles D.normalizedCover far (Finset.Subset.refl _)
  have areas : (∑f∈F,area f upperRadius)=∑f:IncidentFace D.center v,area f.val upperRadius:=
    Finset.sum_subtype _ (fun f=>mem_star f v) _
  have sides : (∑f∈F,side D v f)=(∑f:IncidentFace D.center v,oppositeLength f^2)/upperRadius^2:=by
    rw [Finset.sum_subtype F (fun f=>mem_star f v) (side D v),Finset.sum_div]
    apply Finset.sum_congr rfl;intro f _
    simp only [side,dite_eq_left f.property,div_pow]
  have total : (∑f:D.Face,line D v a u b f)=
      a*(2*Real.pi)+b*(∑f∈F,side D v f)-u*(∑f∈F,area f upperRadius):=by
    rw [show (∑f:D.Face,line D v a u b f)=∑f∈F,line D v a u b f from
      (Finset.sum_subset (Finset.subset_univ F) (fun f _ nf=>by
        have notMem:v∉f.val:=fun h=>nf ((mem_star f v).mpr h)
        simp [line,notMem])).symm]
    calc
      _=∑f∈F,(a*angleAt v f+b*side D v f-u*area f upperRadius):=by
        apply Finset.sum_congr rfl;intro f h;rw [line,ite_eq_left ((mem_star f v).mp h)]
      _=_:=by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,turns]
  have p:(∑f∈F,area f upperRadius)≤((DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.coefficient k:ℝ)/100000)*∑f∈F,side D v f:=by
    rw [sides,areas];simpa only [mul_div_assoc] using poly
  have sq:0≤∑f∈F,side D v f:=Finset.sum_nonneg (fun f _=>by unfold side;split <;> positivity)
  have pay:=mul_le_mul_of_nonneg_left p nonneg
  have pay':=mul_le_mul_of_nonneg_right budget sq
  rw [total]
  linarith only [pay,pay',mul_assoc u ((DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.coefficient k:ℝ)/100000) (∑f∈F,side D v f)]

/-- Allocate all thirteen physical non-owner stars to their actual incident triangles.
The residual charge on any triangle is obtained by summing its own corners. -/
theorem all_stars (named : Fin 13→Fin D.m) (inside : ∀v,named v∈Q D)
    (key : Fin 13→DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key)
    (degrees:∀v,(neighbors D.center (named v)).card=DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.degree (key v))
    (a u b : Fin 13→ℝ) (nonneg:∀v,0≤u v)
    (budget:∀v,u v*((DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.coefficient (key v):ℝ)/100000)≤b v) :
    (∑v,a v)*(2*Real.pi)≤∑f:D.Face,∑v,line D (named v) (a v) (u v) (b v) f:=by
  rw [Finset.sum_mul,Finset.sum_comm]
  exact Finset.sum_le_sum (fun v _=>whole D (named v) (inside v) (key v) (degrees v)
    (a v) (u v) (b v) (nonneg v) (budget v))

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarLedger

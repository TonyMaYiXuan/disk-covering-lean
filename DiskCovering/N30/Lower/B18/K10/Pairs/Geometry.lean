module

public import DiskCovering.N30.Lower.B18.K10.Pairs.Axis
public import DiskCovering.N30.Lower.B18.K10.Stars.Geometry

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_vsub_swap vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget K9.Shell.Ears.NinePath.Ring
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {b : ℝ} (D : RadialStrictVoronoiCover n b)

def cost (g : Fin D.m→ℝ) (f : D.Face) := area f upperRadius+∑v∈f.val,g v*angleAt v f

theorem apex (f : D.Face) (x y z : Fin D.m) (hit : f.val={x,y,z})
    (p : ℝ) (hU : D.rho<upperRadius) :
    area f upperRadius+p*angleAt x f≤chordCapacity p (length (vsub (D.center y) (D.center z))/(2*upperRadius)):=by
  have xf:x∈f.val:=by simp [hit]
  let t:IncidentFace D.center x:=⟨f,xf⟩
  have side (i : Fin 2) : other t i=y ∨ other t i=z:=by
    have h:=other_mem t i
    change other t i∈f.val at h
    simpa only [hit,Finset.mem_insert,Finset.mem_singleton,other_ne t i,false_or] using h
  have same:oppositeLength t=length (vsub (D.center y) (D.center z)):=by
    rcases side 0 with k|k <;> rcases side 1 with j|j
    · exact ((other_distinct t) (k.trans j.symm)).elim
    · rw [oppositeLength,k,j]
    · simpa only [oppositeLength,k,j] using length_vsub_swap (D.center z) (D.center y)
    · exact ((other_distinct t) (k.trans j.symm)).elim
  have out:=chord_capacity D.normalizedCover (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le t p
  rw [same] at out
  simpa only [angleAt,dite_eq_left xf,t] using out

theorem rewrite_cost (g : Fin D.m→ℝ) (f : D.Face) (x y z : Fin D.m)
    (hit : f.val={x,y,z}) (a : x≠y) (b : x≠z) (c : y≠z)
    {h v : ℝ} (gx : g x=h+v) (gy : g y=h) (gz : g z=h) :
    cost D g f=area f upperRadius+v*angleAt x f+h*Real.pi:=by
  have total:=face_angles D f
  rw [hit,Finset.sum_insert (by simp [a,b]),Finset.sum_pair c] at total
  rw [cost,hit,Finset.sum_insert (by simp [a,b]),Finset.sum_pair c,gx,gy,gz,←total]
  ring

theorem pair (hU : D.rho<upperRadius) (g : Fin D.m→ℝ) (high : Bool) (j : DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.Kind)
    (x u y z : Fin D.m) (f k : D.Face) (first : f.val={x,y,z}) (second : k.val={u,y,z})
    (xy : x≠y) (xz : x≠z) (uy : u≠y) (uz : u≠z) (yz : y≠z)
    (h : ℝ) (gx : g x=h+(DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.w high j:ℝ)) (gu : g u=h-(DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.p high j:ℝ))
    (gy : g y=h) (gz : g z=h) :
    cost D g f+cost D g k≤(DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.fare high j:ℝ)+2*h*Real.pi:=by
  let d:=length (vsub (D.center y) (D.center z))/(2*upperRadius)
  have rpos:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have a:=apex D f x y z first (DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.w high j) hU
  have b:=apex D k u y z second (- (DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.p high j:ℝ)) hU
  have s:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
    (D.witness_rods f (show y∈f.val by simp [first])) (D.witness_rods f (show z∈f.val by simp [first]))
  have hi:d≤1:=by
    apply (div_le_one (by positivity : 0<2*upperRadius)).mpr
    change length (vsub (D.center y) (D.center z))≤2*D.rho at s
    linarith only [s,hU]
  have both:=DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.pair high j (d:=d) (div_nonneg (length_nonneg _) (by positivity)) hi
  rw [rewrite_cost D g f x y z first xy xz yz gx gy gz,
    rewrite_cost D g k u y z second uy uz yz (by simpa only [sub_eq_add_neg] using gu) gy gz]
  change _≤chordCapacity _ d at a b
  linarith only [a,b,both]

theorem one (hU : D.rho<upperRadius) (g : Fin D.m→ℝ) (f : D.Face) (x y z : Fin D.m)
    (hit : f.val={x,y,z}) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (gx : g x= -0.5) (gy : g y=0) (gz : g z=0) : cost D g f≤(DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.owner:ℝ):=by
  have xf:x∈f.val:=by simp [hit]
  have a:=DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.single (angle_domain xf)
  have b:=face_bound D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f xf
  have c : area f upperRadius≤area f D.rho:=
    div_le_div_of_nonneg_left (abs_nonneg _) (by have r:=Classification.OwnerAreaBudget.positive_radius D;positivity)
      (by have d:=pow_le_pow_left₀ D.radius_nonneg hU.le 2;linarith only [d])
  rw [rewrite_cost D g f x y z hit xy xz yz (h:=0) (v:=-0.5) (by simpa using gx) gy gz]
  linarith only [a,b,c]
end
end DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry

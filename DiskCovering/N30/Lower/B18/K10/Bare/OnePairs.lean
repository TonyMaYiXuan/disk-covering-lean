module

public import DiskCovering.N30.Lower.B18.K10.Joined.Frame
public import DiskCovering.N30.Lower.B18.K10.Pairs.Geometry
meta import DiskCovering.N30.Lower.B18.K10.Pairs.Geometry

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareOne
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget K9.Shell.Ears.NinePath.Ring
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators

def cap (b : Bool) : ℚ:=if b then 1.3864 else 2.1462
def price (b : Bool) : ℚ:=if b then -0.86 else 0

set_option maxRecDepth 200000 in
theorem shared (b : Bool) : Pairs.B18Actual.TenPairAxis.checked (price b) 0.45 (cap b)=true:=by
  cases b <;> native_decide
set_option maxRecDepth 200000 in
theorem single : B16.StarAngleSupport.check (-0.86) 0.5361 18 0 3.142=true:=by native_decide

noncomputable section
variable {n : Nat} (D : RadialStrictVoronoiCover n radius)
def charge (_x y : Fin D.m) (f : D.Face):=area f upperRadius-0.86*angleAt y f
def exterior (f : D.Face):=area f upperRadius-0.45*sector D (Finset.univ\Q D) f

theorem bonded (x y a b o : Fin D.m) (f g : D.Face) (kind : Bool)
    (inner : f.val={if kind then y else x,a,b}) (outer : g.val={o,a,b})
    (unique : (if kind then x else y)∉f.val)
    (shellA : a∈Q D) (shellB : b∈Q D) (owner : o∉Q D) :
    charge D x y f+exterior D g≤(cap kind:ℝ):=by
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have subset : g.val∩(Finset.univ\Q D)={o}:=by
    ext j
    simp only [outer,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨eq|eq|eq,out⟩
      · exact eq
      · exact (out (eq.symm ▸ shellA)).elim
      · exact (out (eq.symm ▸ shellB)).elim
    · rintro rfl;exact ⟨Or.inl rfl,owner⟩
  have sectorEq : sector D (Finset.univ\Q D) g=angleAt o g:=by rw [sector_on,subset,Finset.sum_singleton]
  let d:=length (vsub (D.center a) (D.center b))/(2*upperRadius)
  have pos:0<2*upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have step:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
    (D.witness_rods g (show a∈g.val by simp [outer])) (D.witness_rods g (show b∈g.val by simp [outer]))
  have hi:d≤1:=by
    apply (div_le_one pos).mpr
    change length (vsub (D.center a) (D.center b))≤2*D.rho at step
    linarith only [step,hU]
  have q:=Pairs.B18Actual.TenPairGeometry.apex D f _ a b inner (price kind) hU
  have r:=Pairs.B18Actual.TenPairGeometry.apex D g o a b outer (-0.45) hU
  have both:=Pairs.B18Actual.TenPairAxis.pair_at (shared kind) (d:=d) (div_nonneg (length_nonneg _) pos.le) hi
  change _≤chordCapacity (price kind) d at q
  change _≤chordCapacity (-0.45) d at r
  rw [exterior,sectorEq,charge]
  cases kind
  · change y∉f.val at unique
    have absent:angleAt y f=0:=by simp [angleAt,unique]
    norm_num [price] at q both;rw [absent];linarith only [q,r,both]
  · norm_num [price] at q both;linarith only [q,r,both]

theorem bridge (x y k : Fin D.m) (f : D.Face) (source : f.val={x,y,k}) :
    charge D x y f≤0.5361:=by
  have hf:y∈f.val:=by simp [source]
  have dom:=angle_domain hf
  have best:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (s:=-0.86) (cap:=0.5361) (q:=(-0.86:ℚ)) (C:=(0.5361:ℚ)) (by norm_num) (by norm_num) single dom
  have lower:=face_bound D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f hf
  have rr:=D.rho_lt.trans radius_lt_upperRadius
  have scaled:area f upperRadius≤area f D.rho:=
    div_le_div_of_nonneg_left (abs_nonneg _) (by have d:=Classification.OwnerAreaBudget.positive_radius D;positivity)
      (by have cmp:=pow_le_pow_left₀ D.radius_nonneg rr.le 2;linarith only [cmp])
  dsimp only [charge]
  linarith only [scaled,lower,best]
end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareOne

module

public import DiskCovering.N30.Lower.B18.K10.Bare.Frames
public import DiskCovering.N30.Lower.B18.K10.Pairs.Sum
meta import DiskCovering.N30.Lower.B18.K10.Pairs.Sum

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareAngle
open Root (upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "J" => Pairs.B18Actual.TenPairChart.actual M T hb
local notation "O" => (Finset.univ\Q D)

def feeAt (p u v : ℝ) (i : Fin M.diagram.m) : ℝ:=(if i=T.x then u else 0)+(if i=T.y then v else 0)-(if i∈O then p else 0)
theorem amount_at (p u v : ℝ) (f : M.diagram.Face) :
    Pairs.B18Actual.TenPairGeometry.cost D (feeAt M T p u v) f=area f upperRadius+
      u*angleAt T.x f+v*angleAt T.y f-p*sector D O f:=by
  have extend : (∑s∈f.val,feeAt M T p u v s*angleAt s f)=∑s : Fin M.diagram.m,feeAt M T p u v s*angleAt s f:=
    Finset.sum_subset (Finset.subset_univ _) (fun v _ h=>by simp [angleAt,h])
  rw [Pairs.B18Actual.TenPairGeometry.cost,extend]
  simp only [feeAt,sub_mul,add_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_ite_mem,Finset.univ_inter,←Finset.mul_sum,sector]
  ring

theorem account_at (p u v : ℝ) :
    (∑f∈Pairs.B18Actual.TenPairChart.layers M,Pairs.B18Actual.TenPairGeometry.cost D (feeAt M T p u v) f)=
    (∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,(area f upperRadius-p*sector D O f))+
       (u+v)*(2*Real.pi):=by
  have noOwner (f : M.diagram.Face) (cf : f∈layer D (Q D) 3) : sector D O f=0:=by
    have card:=(Finset.mem_filter.mp cf).2
    have sub:f.val⊆Q D:=by
      have eq: f.val∩Q D=f.val:=Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [f.card,card])
      exact Finset.inter_eq_left.mp eq
    have empty:f.val∩O=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2 (sub (Finset.mem_inter.mp hv).1)
    rw [sector_on,empty,Finset.sum_empty]
  have dx:T.x∈deepSites M.diagram.center:=by rw [T.pair];simp
  have dy:T.y∈deepSites M.diagram.center:=by rw [T.pair];simp
  have absent (v : Fin M.diagram.m) (dv : v∈deepSites M.diagram.center) (f : M.diagram.Face) (cf : f∈layer D (Q D) 2) : angleAt v f=0:=by
    have nv:v∉f.val:=fun h=>Finset.disjoint_left.mp (Pairs.B18Actual.TenPairChart.distinct M) (at_deep D dv h) cf
    simp [angleAt,nv]
  have first (f : M.diagram.Face) (hf : f∈layer D (Q D) 3) : Pairs.B18Actual.TenPairGeometry.cost D (feeAt M T p u v) f=area f upperRadius+
      u*angleAt T.x f+v*angleAt T.y f:=by rw [amount_at,noOwner f hf];ring
  have second (f : M.diagram.Face) (hf : f∈layer D (Q D) 2) : Pairs.B18Actual.TenPairGeometry.cost D (feeAt M T p u v) f=area f upperRadius-p*sector D O f:=by
    rw [amount_at,absent _ dx f hf,absent _ dy f hf];ring
  rw [Pairs.B18Actual.TenPairChart.layers,Finset.sum_union (Pairs.B18Actual.TenPairChart.distinct M),
    Finset.sum_congr rfl first,Finset.sum_congr rfl second,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,Degrees.B18Actual.TenDegreeBill.central_angles M _ dx,Degrees.B18Actual.TenDegreeBill.central_angles M _ dy]
  ring

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareAngle

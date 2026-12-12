module

public import DiskCovering.N30.Lower.B18.K10.Pairs.Sum

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairExit
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "J" => DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart.actual M T hb
local notation "O" => (Finset.univ\Q D)

def feeAt (u v : ℝ) (i : Fin M.diagram.m) : ℝ:=(if i=T.x then u else 0)+(if i=T.y then v else 0)-(if i∈O then 0.5 else 0)
def fee (b : Bool) := feeAt M T (DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.q b) (DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.q b)

theorem named (b : Bool) (v : Site) : fee M T b (J v)=(DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.price b v:ℝ):=by
  let z0 : Site:=.inr (.inr false)
  let z1 : Site:=.inr (.inr true)
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have ex : I z0=T.x:=rfl
  have ey : I z1=T.y:=rfl
  have tx (v:Site) : (I v=T.x) ↔ v=z0:=by rw [←ex];exact inj.eq_iff
  have ty (v:Site) : (I v=T.y) ↔ v=z1:=by rw [←ey];exact inj.eq_iff
  have out (v:Site) : (I v∈O) ↔ ¬inside v=true:=by simp [Stars.B18Actual.TenStarGeometry.interior M T hb v]
  rcases v with owner|shell|deep
  · simp [fee,feeAt,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart.actual,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart.rename,own,tx,ty,out,z0,z1,inside,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.price,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.label]
  · simp [fee,feeAt,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart.actual,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart.rename,tx,ty,out,z0,z1,inside,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.price,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.label]
  · cases deep <;> simp [fee,feeAt,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart.actual,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart.rename,tx,ty,out,z0,z1,inside,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.price,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.label]

theorem amount_at (u v : ℝ) (f : M.diagram.Face) :
    DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.cost D (feeAt M T u v) f=area f upperRadius+
      u*angleAt T.x f+v*angleAt T.y f-0.5*sector D O f:=by
  have extend : (∑s∈f.val,feeAt M T u v s*angleAt s f)=∑s : Fin M.diagram.m,feeAt M T u v s*angleAt s f:=
    Finset.sum_subset (Finset.subset_univ _) (fun v _ h=>by simp [angleAt,h])
  rw [DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.cost,extend]
  simp only [feeAt,sub_mul,add_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_ite_mem,Finset.univ_inter,←Finset.mul_sum,sector]
  ring

theorem account_at (u v : ℝ) :
    (∑f∈DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart.layers M,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.cost D (feeAt M T u v) f)=
    (∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,(area f upperRadius-0.5*sector D O f))+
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
    have nv:v∉f.val:=fun h=>Finset.disjoint_left.mp (DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart.distinct M) (at_deep D dv h) cf
    simp [angleAt,nv]
  have first (f : M.diagram.Face) (hf : f∈layer D (Q D) 3) : DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.cost D (feeAt M T u v) f=area f upperRadius+
      u*angleAt T.x f+v*angleAt T.y f:=by rw [amount_at,noOwner f hf];ring
  have second (f : M.diagram.Face) (hf : f∈layer D (Q D) 2) : DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.cost D (feeAt M T u v) f=area f upperRadius-0.5*sector D O f:=by
    rw [amount_at,absent _ dx f hf,absent _ dy f hf];ring
  rw [DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart.layers,Finset.sum_union (DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart.distinct M),
    Finset.sum_congr rfl first,Finset.sum_congr rfl second,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,Degrees.B18Actual.TenDegreeBill.central_angles M _ dx,Degrees.B18Actual.TenDegreeBill.central_angles M _ dy]
  ring

theorem amount (b : Bool) (f : M.diagram.Face) :
    DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.cost D (fee M T b) f=area f upperRadius+
      (DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.q b:ℝ)*angleAt T.x f+(DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.q b:ℝ)*angleAt T.y f-0.5*sector D O f:=
  amount_at M T _ _ f

theorem account (b : Bool) :
    (∑f∈DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart.layers M,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.cost D (fee M T b) f)=
    (∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,(area f upperRadius-0.5*sector D O f))+
       (2*(DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.q b:ℝ))*(2*Real.pi):=by
  simpa only [fee,two_mul] using account_at M T (DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.q b) (DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.q b)

include hb in
theorem lower (b : Bool) (hm : M.diagram.m=30) (ear : b=false → 1≤ears D) :
    (DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.budget b:ℝ)≤∑f∈DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart.layers M,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairGeometry.cost D (fee M T b) f:=by
  rw [account]
  have bound:=K9.Shell.B18Actual.NineAnnulus.inner_lower M T.P T.whole hm hb
  have n0:0≤(ears D:ℝ):=by positivity
  cases b with
  | false=>
    have e : (1:ℝ)≤(ears D:ℝ):=by exact_mod_cast ear rfl
    norm_num [DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.budget,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.q] at bound ⊢
    linarith only [bound,e,Real.pi_gt_d6]
  | true=>
    norm_num [DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.budget,DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.q] at bound ⊢
    linarith only [bound,n0,Real.pi_gt_d6]

include hb in
theorem exclude (hm : M.diagram.m=30) (b : Bool) (ear : b=false → 1≤ears D)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (source : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (check : DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.check (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) b=true) : False:=by
  have raw:=Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1
  obtain ⟨size,_,_⟩:=of_decide_eq_true raw.1
  obtain ⟨e,physical⟩:=DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairChart.chart M T hb hm _ source size
  have upper:=DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairSum.total D (M.diagram.rho_lt.trans radius_lt_upperRadius) (fee M T b) J b (named M T hb b)
    _ _ e physical _ check
  exact (not_lt_of_ge (lower M T hb b hm ear)) upper

include hb in
theorem four_five (hm : M.diagram.m=30) (a : T.a=1) (b : T.b=2) : False:=by
  obtain ⟨c,mem,src⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  rw [a,b] at mem
  exact exclude M T hb hm true (by simp) c src ((Finset.checkAll_eq_true _ _).mp DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.low c mem)

include hb in
theorem five_five_one (hm : M.diagram.m=30) (ear : ears D=1) (a : T.a=2) (b : T.b=2) : False:=by
  obtain ⟨c,mem,src⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  rw [a,b] at mem
  exact exclude M T hb hm false (by simp [ear]) c src ((Finset.checkAll_eq_true _ _).mp DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.mid c mem)

include hb in
theorem four_six_one (hm : M.diagram.m=30) (ear : ears D=1) (a : T.a=1) (b : T.b=3) : False:=by
  obtain ⟨c,mem,src⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  rw [a,b] at mem
  exact exclude M T hb hm false (by simp [ear]) c src ((Finset.checkAll_eq_true _ _).mp DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan.markedFourSix c mem)
end
end DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairExit

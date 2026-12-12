module

public import DiskCovering.N30.Lower.B16.Leaf.Area
public import DiskCovering.N30.Lower.B17.FourDeep.Pair

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaf.FlankPrices
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification Classification.FourStar Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open B16.StarFaceGeometry B16.TwoFiveStars B16.StarAngleSupport
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Classification.OwnerAreaBudget
open Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Both noncentral vertices of the sector are retained on the other face. -/
def Across (x : Fin D.m) (f g : D.Face) : Prop :=
  x∈f.val ∧ ∀v∈f.val,v≠x → v∈g.val

private theorem pair (x : Fin D.m) (f g : D.Face) (link : Across D x f g) :
    area f D.rho+area g D.rho+5/8*angleAt x f≤3.2914 := by
  let t : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.IncidentFace D.center x:=⟨f,link.1⟩
  let a:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.other t 0
  let b:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.other t 1
  have af : a∈f.val:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.other_mem t 0
  have bf : b∈f.val:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.other_mem t 1
  have ax : a≠x:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.other_ne t 0
  have bx : b≠x:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.other_ne t 1
  have ab : a≠b:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.other_distinct t
  have ag:=link.2 _ af ax
  have bg:=link.2 _ bf bx
  obtain ⟨v,vg,va,vb⟩:=face_exists_third_label g a b
  let d:=length (vsub (D.center b) (D.center a))/(2*D.rho)
  have d0 : 0≤d:=div_nonneg (length_nonneg _) (by have h:=positive_radius D;positivity)
  have d1 : d≤1:=by
    apply (div_le_iff₀ (show 0<2*D.rho by have h:=positive_radius D;positivity)).mpr
    have h:=edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods f bf) (D.witness_rods f af)
    simpa only [one_mul,edgeLength] using h
  have left:=OneDeep.Nine.triangle_at D D.rho (positive_radius D) le_rfl f link.1 af bf ax bx ab (5/8)
  have right:=OneDeep.Nine.triangle_at D D.rho (positive_radius D) le_rfl g vg ag bg va.symm vb.symm ab 0
  linarith only [left,right,DiskCovering.N30.Lower.B17.FourDeep.pairs (d:=d) d0 d1]

theorem four {x : Fin D.m} (hi : x∉unitBoundaryCells D.center) (deg : (neighbors D.center x).card=4)
    {f g u v : D.Face} (fg : f≠g) (fu : Across D x f u) (gv : Across D x g v) :
    (∑ t∈B16.StarFaceGeometry.star D.center x,area t D.rho)+area u D.rho+area v D.rho≤6.301 := by
  obtain ⟨C⟩:=exists_ring D hi deg
  have indices (t : D.Face) (xt : x∈t.val) : ∃j,inner C j=t:=by
    have m: t∈Finset.univ.image (inner C):=by rw [full C hi deg];exact (mem_star _ _).mpr xt
    obtain ⟨j,_,h⟩:=Finset.mem_image.mp m
    exact ⟨j,h⟩
  obtain ⟨i,fi⟩:=indices f fu.1
  obtain ⟨j,gj⟩:=indices g gv.1
  have ij : i≠j:=fun h=>fg (fi.symm.trans ((congrArg (inner C) h).trans gj))
  let edge:=fun a : Fin 4=>sqDist (D.center (C.p a)) (D.center (C.p (a+1)))
  let r:=D.rho
  have charge (a : Fin 4) (t h : D.Face) (eq : inner C a=t) (across : Across D x t h) :
      edge a+4*r^2*area h r≤8.602*r^2:=by
    have nd : ∀ a : Fin 4,a≠a+1:=by decide
    have m:=across.2 _ (eq ▸ ((index_mem C a a).mpr (Or.inl rfl))) (C.neighbor a).1.symm
    have n:=across.2 _ (eq ▸ ((index_mem C a _).mpr (Or.inr rfl))) (C.neighbor _).1.symm
    have H:=flank_charge D h (C.inj.ne (nd a)) m n
    dsimp only [edge,r]
    linarith only [H]
  have steps (k : Fin 4) : edge k + (if k=i then 4*r^2*area u r else 0) +
      (if k=j then 4*r^2*area v r else 0) ≤
      4*r^2+(if k=i then 4.602*r^2 else 0)+(if k=j then 4.602*r^2 else 0) := by
    by_cases a:k=i
    · subst k;simp only [↓reduceIte,ite_eq_right ij,add_zero];linarith only [charge i f u fi fu]
    by_cases b:k=j
    · subst k;simp only [↓reduceIte,ite_eq_right a,add_zero];linarith only [charge j g v gj gv]
    · simpa [a,b,edge,r] using B16.Leaf.four_side D C k
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>steps k)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have quad:=B16.Leaf.four_rim D C hi deg
  change 4*r^2*(∑ t∈B16.StarFaceGeometry.star D.center x,area t r)≤∑ i,edge i at quad
  apply (mul_le_mul_iff_right₀ (show 0<4*r^2 by have h:=positive_radius D;dsimp only [r];positivity)).mp
  linarith only [sum,quad]

theorem five {x : Fin D.m} (hi : x∉unitBoundaryCells D.center) (deg : (neighbors D.center x).card=5)
    {f g u v : D.Face} (fg : f≠g) (fu : Across D x f u) (gv : Across D x g v) :
    (∑ t∈B16.StarFaceGeometry.star D.center x,area t D.rho)+area u D.rho+area v D.rho≤7*maximumArea-1/3 := by
  let S:=B16.StarFaceGeometry.star D.center x
  let T:=S\{f,g}
  have mem : {f,g}⊆S:=by simp only [S,Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_star];exact ⟨fu.1,gv.1⟩
  have count:=Finset.card_sdiff_add_card_eq_card mem
  change T.card+({f,g}:Finset D.Face).card=S.card at count
  rw [Finset.card_pair fg,show S.card=5 from (star_card D.normalizedCover hi).trans deg] at count
  have tc : T.card=3:=by omega
  let bill:=fun t : D.Face=>area t D.rho+5/8*angleAt x t
  have singles (t : D.Face) (ht : t∈T) : bill t≤2.0342:=by
    have hx:=(mem_star _ _).mp (Finset.mem_sdiff.mp ht).1
    have pay:=(DiskCovering.N30.Lower.B17.FourDeep.supports (angle_domain hx)).1
    dsimp only [bill]
    linarith only [pay,face_bound D.normalizedCover (positive_radius D) t hx]
  have rest:=Finset.sum_le_sum singles
  simp only [Finset.sum_const,nsmul_eq_mul,tc] at rest
  have split:=Finset.sum_sdiff (f:=bill) mem
  change (∑ t∈T,bill t)+(∑ t∈({f,g}:Finset D.Face),bill t)=∑ t∈S,bill t at split
  have sBill : (∑ t∈S,bill t)=(∑ t∈S,area t D.rho)+5/8*(2*Real.pi):=by
    simp only [bill,S,Finset.sum_add_distrib,←Finset.mul_sum,all_angles D.normalizedCover hi (Finset.Subset.refl _)]
  rw [Finset.sum_pair fg,sBill] at split
  dsimp only [bill] at split rest
  linarith only [split,rest,pair D x f u fu,pair D x g v gv,maximum_lower,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B17.Leaf.FlankPrices

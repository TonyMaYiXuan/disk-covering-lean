module

public import DiskCovering.N30.Lower.B17.FourDeep.Pair

@[expose] public section

namespace DiskCovering.N30.Lower.B17.FourDeep
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarAngleSupport B16.StarFaceGeometry B16.TwoFiveStars DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree OneDeep.Nine
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {z w : Fin D.m}

/-- Two genuine deep endpoints fix the two opposite faces of a seven-face
patch. Injectivity of the original mate map makes their charges disjoint. -/
theorem seven_tax (dz : z∈deepSites D.center) (dw : w∈deepSites D.center)
    (adj : VoronoiAdjacent D.center z w) (five : (neighbors D.center z).card=5) :
    (1/3:ℝ)<Classification.B17Profile.Outer.SeventeenProfile.coreTax D:=by
  let F:=B16.StarFaceGeometry.star D.center z
  let L:=Finset.univ.filter (fun i : OneDeep.Nine.Star D z=>w∈i.val.val)
  let t:=mate D dz
  let Y:=L.image t
  let U:=Finset.univ\L
  let X:=F∪Y
  let amt (f : D.Face):=area f D.rho
  let s (i : OneDeep.Nine.Star D z):=amt i.val+(5/8)*angleAt z i.val
  have iz:=mem_interiorSites.mp (Finset.mem_sdiff.mp dz).1
  have iw:=mem_interiorSites.mp (Finset.mem_sdiff.mp dw).1
  have pos:=Classification.OwnerAreaBudget.positive_radius D
  have FI : F.card=5:=(star_card D.normalizedCover iz).trans five
  have ci : Fintype.card (OneDeep.Nine.Star D z)=5:=
    (incident_card_eq_neighbor_card D.normalizedCover iz).trans five
  have origin : L.image Subtype.val=Finset.univ.filter (fun f : D.Face=>z∈f.val ∧ w∈f.val):=by
    ext f
    constructor
    · intro f0
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp f0
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property,(Finset.mem_filter.mp hi).2⟩
    · intro hit
      obtain ⟨hz,hw⟩:=(Finset.mem_filter.mp hit).2
      exact Finset.mem_image.mpr ⟨⟨f,hz⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩,rfl⟩
  have two : L.card=2:=by
    rw [←Finset.card_image_of_injective L Subtype.val_injective,origin]
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card D.normalizedCover iz adj
  have yin : Y.card=2:=(Finset.card_image_of_injective L (mate_injective D dz)).trans two
  have ucard : U.card=3:=by
    dsimp only [U]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ci, two]
  have off : Disjoint F Y:=by
    apply Finset.disjoint_left.mpr
    intro g hit orig
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp orig
    exact off_star D dz i ((mem_star _ _).mp hit)
  have inside : X⊆core D:=by
    intro g hg
    rcases Finset.mem_union.mp hg with hit|hit
    · exact star_inside D dz ⟨g,(mem_star _ _).mp hit⟩
    · obtain ⟨i,member,rfl⟩:=Finset.mem_image.mp hit
      have on : w∈i.val.val:=(Finset.mem_filter.mp member).2
      rw [face_eq i,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at on
      obtain ⟨_,l,r⟩:=across_mate D dz i
      have wg : w∈(t i).val:=by
        rcases on with same|a|b
        · exact (adj.1 same.symm).elim
        · exact a.symm ▸ l
        · exact b.symm ▸ r
      exact star_inside D dw ⟨t i,wg⟩
  have pair:=Finset.sum_le_sum (s:=L) (fun i _=>paired D dz i)
  change (∑ i∈L,(s i+amt (t i)))≤∑ _∈L,(3.2914:ℝ) at pair
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,two] at pair
  have unpaired (i : OneDeep.Nine.Star D z): s i≤2.0342:=by
    have a:=face_bound D.normalizedCover pos i.val i.property
    have q:=(supports (angle_domain i.property)).1
    dsimp only [s,amt]
    linarith only [a,q]
  have part:=Finset.sum_le_sum (s:=U) (fun i _=>unpaired i)
  rw [Finset.sum_const,nsmul_eq_mul,ucard] at part
  have whole:=Finset.sum_sdiff (f:=s) (Finset.subset_univ L)
  change (∑i∈U,s i)+(∑i∈L,s i)=∑i,s i at whole
  have ss : (∑ f∈F,(amt f+(5/8)*angleAt z f))=∑ i,s i:=
    Finset.sum_subtype F (fun f=>mem_star f z) _
  rw [Finset.sum_add_distrib,←Finset.mul_sum,all_angles D.normalizedCover iz (Finset.Subset.refl F)] at ss
  have coord : (∑ f∈Y,amt f)=∑ i∈L,amt (t i):=Finset.sum_image (mate_injective D dz).injOn
  have count : X.card=7:=by dsimp only [X]; rw [Finset.card_union_of_disjoint off, FI, yin]
  have subset : (∑f∈X,tax D.rho f)≤Classification.B17Profile.Outer.SeventeenProfile.coreTax D:=
    Finset.sum_le_sum_of_subset_of_nonneg inside (fun f _ _=>tax_nonneg D.normalizedCover pos f)
  have total : (∑ f∈X,tax D.rho f)=7*maximumArea-((∑f∈F,amt f)+∑f∈Y,amt f):=by
    simp only [tax,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,count]
    rw [show X=F∪Y from rfl,Finset.sum_union off]; norm_num [amt]
  norm_num only [Nat.cast_ofNat] at part pair
  linarith only [subset,total,coord,ss,whole,part,pair,maximum_lower,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B17.FourDeep

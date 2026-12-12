module

public import DiskCovering.N30.Lower.Classification.B16Profile.TwinFaces

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Twin
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.StarAngleSupport
open DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Two disjoint real ear tips and a third, disjoint, five-valent deep star
exceed the total area available at the original sixteen boundary switches. -/
theorem incompatible (root : InteriorVertex D.center) (hn : D.m=29) (hb : D.B=16) (hU : D.rho<upperRadius)
    (Y : Finset (Fin D.m)) (sub : Y⊆Q D) (two : Y.card=2) (z : Fin D.m)
    (dz : z∈deepSites D.center) (five : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card=5)
    (ind : ∀ f : D.Face,∀ x∈f.val∩Y,∀ y∈f.val∩Y,x=y)
    (sep : ∀ f : D.Face,z∈f.val → ¬receives D Y f)
    (exterior : (Finset.univ.filter (fun i : Fin D.B=>receives D Y (face D i))).card≤4)
    (interior : ((otherFaces D).filter (receives D Y)).card≤6) : False := by
  let T:=Finset.univ.filter fun i : Fin D.B=>receives D Y (face D i)
  let F:=otherFaces D
  let cost:=fun f : D.Face=>area f upperRadius+0.664*sector D Y f
  let L:=layer D (Q D) 1
  have t : (T.card:ℝ)≤4:=by exact_mod_cast exterior
  have u : ((F.filter (receives D Y)).card:ℝ)≤6:=by exact_mod_cast interior
  have map:=singles D root hn hb hU
  have injection:=DiskCovering.N30.Lower.Classification.OwnerTriangle.faces_injective D hn hb hU
  have countL : L.card=16:=by
    dsimp only [L]; rw [←map,Finset.card_image_of_injective _ injection,Finset.card_univ,Fintype.card_fin,hb]
  have countF : F.card=24:=by
    have C:=(diagram_faces D).2
    have A:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
    rw [Finset.card_univ,show Fintype.card D.Face=D.faces.card from Fintype.card_coe _] at A
    change F.card+L.card=D.faces.card at A
    omega
  have U (i : Fin D.B) : face D i∈L:=by dsimp only [L]; rw [←map]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have outside:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>outer D hU Y sub i (U i))
  have bound (i : Fin D.B) : (if receives D Y (face D i) then (3.287:ℝ) else 2.6615)=
      2.6615+(if receives D Y (face D i) then 0.6255 else 0):=by split_ifs <;> norm_num
  have calcOut : (∑ i,cost (face D i))+11.523*(2*Real.pi) ≤
      DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux D/(2*upperRadius^2)+16*2.6615+(T.card:ℝ)*0.6255 := by
    have LHS : (∑ i,(cost (face D i)+11.523*edgeTurn D i))=(∑ i,cost (face D i))+11.523*(2*Real.pi):=by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,full_turns D]
    have off : (∑ i : Fin D.B,(if receives D Y (face D i) then (3.287:ℝ) else 2.6615))=
        16*2.6615+(T.card:ℝ)*0.6255:=by
      simp_rw [bound]
      simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
        Finset.card_univ,Fintype.card_fin,hb,Nat.cast_ofNat,T]
    have RHS : (∑ i,(edgeCross D i/(2*upperRadius^2)+(if receives D Y (face D i) then (3.287:ℝ) else 2.6615)))=
        DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux D/(2*upperRadius^2)+16*2.6615+(T.card:ℝ)*0.6255 := by
      rw [Finset.sum_add_distrib,←Finset.sum_div,off,add_assoc]; rfl
    change (∑ i,(cost (face D i)+11.523*edgeTurn D i))≤_ at outside
    exact LHS ▸ RHS ▸ outside
  have paid:=Finset.sum_le_sum (s:=F) (fun f _=>inside D hU Y z f (ind f) (sep f))
  let tax:=fun f : D.Face=>DiskCovering.N30.Lower.B16.TwoFiveStars.tax D.rho f
  let S:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center z
  change (∑ f∈F,(cost f+(if f∈S then tax f else 0)))≤_ at paid
  have sF : S⊆F:=by
    intro f hf
    have h:=(DiskCovering.N30.Lower.Classification.BoundaryFacePrices.deep_star_outside D dz) hf
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by rw [←map]; exact (Finset.mem_sdiff.mp h).2⟩
  have filt : F.filter (fun f=>f∈S)=S:=by
    ext f; simp only [Finset.mem_filter]; exact ⟨And.right,fun h=>⟨sF h,h⟩⟩
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,filt,Finset.sum_const,
    nsmul_eq_mul,countF,Nat.cast_ofNat] at paid
  have credit:=DiskCovering.N30.Lower.B16.TwoFiveStars.single D.normalizedCover (DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D)
    (mem_interiorSites.mp (Finset.mem_sdiff.mp dz).1) five
  change 27/100<∑ f∈S,tax f at credit
  have total' : (∑ f∈F,cost f)+(∑ i,cost (face D i))=∑ f:D.Face,cost f := by
    have eq : (∑ f∈L,cost f)=∑ i,cost (face D i):=by
      dsimp only [L]; rw [←map,Finset.sum_image injection.injOn]
    rw [←eq]
    exact Finset.sum_sdiff (Finset.subset_univ L)
  have sec : (∑ f:D.Face,sector D Y f)=(Y.card:ℝ)*(2*Real.pi):=by
    unfold sector
    rw [Finset.sum_comm]
    have a (z : Fin D.m) (hz : z∈Y) : (∑ f:D.Face,angleAt z f)=2*Real.pi :=
      all_angles D.normalizedCover (mem_interiorSites.mp (sub hz)) (Finset.subset_univ _)
    rw [Finset.sum_congr rfl a,Finset.sum_const,nsmul_eq_mul]
  have tc : (∑ f:D.Face,cost f)=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux D/(2*upperRadius^2)+0.664*(4*Real.pi) := by
    simp only [cost,Finset.sum_add_distrib,←Finset.mul_sum,B17Profile.Outer.SeventeenProfile.total,sec,two,Nat.cast_ofNat]
    ring
  rw [tc] at total'
  linarith only [t,u,total',calcOut,paid,credit,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Twin

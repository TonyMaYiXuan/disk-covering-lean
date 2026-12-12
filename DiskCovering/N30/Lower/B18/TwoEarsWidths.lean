module

public import DiskCovering.N30.Lower.B18.TwoEarsLong

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars.Fan
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.BoundaryFacePrices
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem width_floor (hm : D.m=30) (hb : D.B=18) (hU : D.rho<upperRadius) {span : MixedSpan D}
    (A : TwoCuts D span) :
    let width:=fun i=>edgeTurn D i+edgeTurn D (N D i)
    0.064≤width A.i ∧ 0.064≤width A.j:=by
  let E:=(Finset.univ : Finset (Fin D.B))\slots D A.i A.j
  let F:=layer D (Q D) 0
  let U:=Finset.univ\F
  let V:=edgeCross D
  let C:=fun j=>cross (D.center (O D j)) (D.center (O D (N D (N D j))))
  let part:=fun j=>edgeTurn D j+edgeTurn D (N D j)
  let w:=2*upperRadius^2
  let areaF:=fun f : D.Face=>area f upperRadius
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have dis:=Classification.B17Profile.Outer.SeventeenProfile.disjoint_edges D span A.diff
  rw [A.lx,A.ly] at dis
  have ne (j : Fin D.B) : j≠N D j:=fun e=>(boundary_labels D j).2.2 (congrArg (O D) e)
  have ec : E.card=14:=by dsimp only [E];rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),slots,
      Finset.card_union_of_disjoint dis,Finset.card_pair (ne A.i),Finset.card_pair (ne A.j),Finset.card_univ,Fintype.card_fin,hb]
  have allSum (k : Fin D.B→ℝ) :
      (∑t∈E,k t)+((k A.i+k (N D A.i))+(k A.j+k (N D A.j)))=∑t,k t:=by
    simpa only [E,slots,Finset.sum_union dis,Finset.sum_pair (ne A.i),Finset.sum_pair (ne A.j)] using
      Finset.sum_sdiff (Finset.subset_univ (slots D A.i A.j)) (f:=k)
  have pay (i : Fin D.B) : 1.83*edgeTurn D i≤V i+0.42855:=by
    obtain ⟨hg,hh,h1,geo,cr⟩:=switch_angle_budget D hU i
    have h:=(Classification.AngleSupport.affine_support Classification.AngleSupport.fifteen_checked (by norm_num [Classification.AngleSupport.fifteenSlope]) (by norm_num [Classification.AngleSupport.fifteenCharge]) hg hh h1 geo).trans_eq
      (congrArg (fun x : ℝ=>x+(Classification.AngleSupport.fifteenCharge:ℝ)) cr.symm)
    norm_num [Classification.AngleSupport.fifteenSlope,Classification.AngleSupport.fifteenCharge] at h
    dsimp only [edgeTurn,V,edgeCross]
    linarith only [h]
  have normal:=Finset.sum_le_sum (s:=E) (fun i _=>pay i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,ec,Nat.cast_ofNat] at normal
  have raw:=allSum V
  have turn:=allSum (edgeTurn D)
  rw [full_turns] at turn
  have crop (f : Subscribers D) (j : Fin D.B) (ear : Ear D f.val j) :
      w*areaF (face D j)=V j+V (N D j)-C j ∧ (Classification.OwnerTriangle.chordRate:ℝ)*part j≤C j ∧ part j≤0.5654:=by
    have ar:=ear_identity D ear
    obtain ⟨_,_,fee⟩:=Classification.OwnerTriangle.chord D j hU f.val ear.endpoints.1 ear.endpoints.2
    exact ⟨by simpa only [w,areaF,V,edgeCross,C,mul_comm] using ar,fee,(DiskCovering.N30.Lower.B18.OriginalEars.ear_geometry D hU f.property ear).t1⟩
  obtain ⟨left,lo,L⟩:=crop A.x A.i A.first
  obtain ⟨right,ro,R'⟩:=crop A.y A.j A.second
  have card : U.card=38:=by
    have e:=(diagram_faces D).2
    dsimp only [U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    dsimp only [F]
    rw [A.original,Finset.card_pair A.distinct]
    change Fintype.card D.Face-2=38
    rw [show Fintype.card D.Face=D.faces.card from Fintype.card_coe _]
    omega
  have unit (f : D.Face) : areaF f≤1.2993:=by
    dsimp only [areaF]
    linarith only [Classification.B17Profile.Marked.SeventeenProfile.scaled_face D hU.le f (f.labels_mem 0),(ten_supports (angle_domain (f.labels_mem 0))).1]
  have small:=Finset.sum_le_sum (s:=U) (fun f _=>unit f)
  rw [Finset.sum_const,nsmul_eq_mul,card] at small
  have net:=Finset.sum_sdiff (Finset.subset_univ F) (f:=areaF)
  change (∑f∈U,areaF f)+(∑f∈F,areaF f)=∑f,areaF f at net
  rw [show F={face D A.i,face D A.j} from A.original,Finset.sum_pair A.distinct] at net
  have full : ∑j,V j=w*(∑ f : D.Face,areaF f):=by
    have h:=total D
    change (∑f : D.Face,areaF f)=(∑j,V j)/w at h
    have ww : w≠0:=by dsimp [w];positivity
    simpa only [mul_comm] using ((eq_div_iff ww).mp h).symm
  let k:ℝ:=Classification.OwnerTriangle.chordRate
  have nr : 0≤w:=by dsimp [w];positivity
  have totalWidth : 0.63<part A.i+part A.j:=by
    have budget : 1.83*(2*Real.pi-part A.i-part A.j)-14*0.42855+k*(part A.i+part A.j)≤
        w*(38*1.2993):=by
      have eq:=congrArg (fun s : ℝ=>w*s) net
      change k*part A.i≤C A.i at lo
      change k*part A.j≤C A.j at ro
      dsimp only [part] at *
      linarith only [full,eq,left,right,raw,lo,ro,turn,normal,mul_le_mul_of_nonneg_left small nr]
    norm_num [w,k,upperRadius,upperRadiusQ,Classification.OwnerTriangle.chordRate,Classification.OwnerTriangle.width] at budget
    linarith only [budget,Real.pi_gt_d6]
  exact ⟨by linarith only [totalWidth,R'],by linarith only [totalWidth,L]⟩

end
end DiskCovering.N30.Lower.B18.TwoEars.Fan

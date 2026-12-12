module

public import DiskCovering.N30.Lower.B16.StarAngleSupport
public import DiskCovering.N30.Lower.B17.OneDeep.Nine.Prices
public import DiskCovering.N30.Lower.B18.Caps.Quad.Outer
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalNetwork
meta import DiskCovering.N30.Lower.B16.StarAngleSupport
meta import DiskCovering.N30.Lower.B17.OneDeep.Nine.Prices
meta import DiskCovering.N30.Lower.B18.Caps.Quad.Outer
meta import DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalNetwork

@[expose] public section
namespace DiskCovering.N30.Lower.B17.DeepGeometry.DeepPairCeiling
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg vsub)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ShortCaps
open Classification.BoundaryFacePrices B16.StarFaceGeometry B16.TwoFiveStars B16.StarAngleSupport
open OneDeep.Nine Cuts.CutPrices DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators
noncomputable section

private theorem acute {d p : ℝ} (d0 : 0≤d) (d1 : d≤1) (np : p≤0) :
    chordCapacity p d=faceSupport (Real.arcsin d)+p*Real.arcsin d := by
  let a:=Real.arcsin d
  have sa : Real.sin a=d:=Real.sin_arcsin (by linarith only [d0]) d1
  have ca : Real.cos a=Real.sqrt (1-d^2):=Real.cos_arcsin _
  have dc:=mul_nonneg d0 (Real.sqrt_nonneg (1-d^2))
  have price:=mul_le_mul_of_nonpos_left (show a≤Real.pi-a by linarith only [Real.arcsin_le_pi_div_two d]) np
  change max (d*(1+Real.sqrt (1-d^2))+p*a) (d*(1-Real.sqrt (1-d^2))+p*(Real.pi-a))=faceSupport a+p*a
  rw [max_eq_left (by nlinarith only [dc,price]),faceSupport,sa,ca]

set_option maxRecDepth 2000 in
private theorem angle_price (d : ℝ) (lo : 0≤d) (hi : d≤1) :
    chordCapacity (-(9/4)) d+chordCapacity 0 d≤74/100:=by
  have fit:=check_sound (k:=-9/8) (cap:=37/100) 18 (a:=0) (b:=13/4) (x:=Real.arcsin d)
    (by native_decide) ⟨by simpa using Real.arcsin_nonneg.mpr lo,by
      have bound:=Real.arcsin_le_pi_div_two d;norm_num;linarith only [bound,Real.pi_lt_d2]⟩
  rw [acute lo hi (by norm_num),acute lo hi (by norm_num)]
  norm_num at fit ⊢
  linarith only [fit]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
theorem two_faces {z : Fin D.m} (dz : z∈deepSites D.center) (hU : D.rho<upperRadius) (f : Star D z) :
    area f.val upperRadius+area (mate D dz f) upperRadius≤74/100+9/4*faceAngle f:=by
  let g:=mate D dz f
  let a:=other f 0
  let b:=other f 1
  let d:=length (vsub (D.center b) (D.center a))/(2*upperRadius)
  obtain ⟨_,ag,bg⟩:=across_mate D dz f
  obtain ⟨v,vg,va,vb⟩:=face_exists_third_label g a b
  have pos : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have e:=triangle_at D upperRadius pos hU.le f.val f.property (other_mem f 0) (other_mem f 1)
    (other_ne f 0) (other_ne f 1) (other_distinct f) (-(9/4))
  have w:=triangle_at D upperRadius pos hU.le g vg ag bg va.symm vb.symm (other_distinct f) 0
  have rd:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods g bg) (D.witness_rods g ag)
  change length (vsub (D.center b) (D.center a))≤2*D.rho at rd
  have up:=angle_price d (div_nonneg (length_nonneg _) (by positivity))
    ((div_le_one (by positivity)).mpr (by linarith only [rd,hU]))
  change area f.val upperRadius+(-(9/4))*angleAt z f.val≤chordCapacity (-(9/4)) d at e
  change area g upperRadius+0*angleAt v g≤chordCapacity 0 d at w
  simp only [angleAt,dite_eq_left f.property] at e
  linarith only [e,w,up]

private theorem at_most_one_inside (j : Fin D.B) : ((assigned D j).val∩Q D).card≤1:=by
  by_cases h : starts D j
  · simpa only [assigned,dite_eq_left h] using (Finset.mem_filter.mp (tag D j h).x.property).2.le
  rw [assigned,dite_eq_right h]
  by_cases p:IsOwnerFace D (face D j)
  · have e:=(Finset.mem_filter.mp ((pure_iff D _).mp p)).2;omega
  · exact (Finset.mem_filter.mp (B18.Caps.Quad.B18Actual.QuadOuter.mixed_edge D p)).2.le

/-- All real deep stars in a 17-owner, 30-site model have at most nine
neighbors. Both faces on every link edge are charged once. The outer lots
are disjoint from them even in the presence of original owner ears. -/
theorem nine {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    {z : Fin M.diagram.m} (dz : z∈deepSites M.diagram.center) : (neighbors M.diagram.center z).card≤9:=by
  let G:=M.diagram
  let A:=(Finset.univ : Finset (Star G z)).image Subtype.val
  let B:=(Finset.univ : Finset (Star G z)).image (mate G dz)
  let O:=(Finset.univ : Finset (Fin G.B)).image (assigned G)
  let U:=A∪B
  let V:=O∪U
  let W:=(Finset.univ : Finset G.Face)\V
  let N:=Fintype.card (Star G z)
  have hU:=G.rho_lt.trans radius_lt_upperRadius
  have mix:=mixed_span_seventeen G hb hm.le hU
  have off : Disjoint A B:=by
    apply Finset.disjoint_left.mpr;intro f ha hb'
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp hb'
    exact off_star G dz j (eq.symm ▸ i.property)
  have outer : Disjoint O U:=by
    apply Finset.disjoint_left.mpr;intro f hf hu
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hf
    have rank:=at_most_one_inside G k
    rcases Finset.mem_union.mp hu with a|b
    · obtain ⟨i,_,eq⟩:=Finset.mem_image.mp a
      have cen:=Finset.mem_filter.mp (star_inside G dz i);rw [eq] at cen;omega
    · obtain ⟨i,_,eq⟩:=Finset.mem_image.mp b
      rcases mate_domain G dz i with m|m <;> have e:=(Finset.mem_filter.mp m).2 <;> rw [eq] at e <;> omega
  have vi:Function.Injective (Subtype.val : Star G z→G.Face):=Subtype.val_injective
  have mi:=mate_injective G dz
  have countO : O.card=17:=by
    rw [Finset.card_image_of_injective _ (Cuts.CutPrices.injective G mix M.root),Finset.card_univ,Fintype.card_fin,hb]
  have wcard:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V)
  change W.card+V.card=(Finset.univ : Finset G.Face).card at wcard
  simp only [V,U,Finset.card_union_of_disjoint outer,Finset.card_union_of_disjoint off] at wcard
  have hStar : (Finset.univ : Finset (Star G z)).card=N:=Finset.card_univ
  rw [countO,Finset.card_image_of_injective _ vi,Finset.card_image_of_injective _ mi,hStar,Finset.card_univ] at wcard
  have nt:=Classification.UnifiedKernels.OriginalNetwork.face_count G
  have hmG : G.m=30:=hm
  have hbG : G.B=17:=hb
  have nb:W.card+17+2*N=41:=by omega
  have sumAll : (∑f : G.Face,area f upperRadius)=(∑f∈O,area f upperRadius)+
      (∑f∈A,area f upperRadius)+(∑f∈B,area f upperRadius)+(∑f∈W,area f upperRadius):=by
    have s:=Finset.sum_sdiff (f:=fun f : G.Face=>area f upperRadius) (Finset.subset_univ V)
    change (∑f∈W,area f upperRadius)+(∑f∈V,area f upperRadius)=_ at s
    rw [Finset.sum_union outer,Finset.sum_union off] at s
    linarith only [s]
  have charge:=B18.Caps.Quad.B18Actual.QuadOuter.remainder G mix M.root hU Finset.univ (fun _ _ _=>by simp)
  simp only [Finset.card_univ,Fintype.card_fin,hbG] at charge
  have rest:=Finset.sum_le_sum (s:=W) (fun f _=>B18.Caps.Quad.B18Actual.QuadLedger.unused G hU f)
  simp only [Finset.sum_const,nsmul_eq_mul] at rest
  have big:=Finset.sum_le_sum (s:=Finset.univ) (fun (f : Star G z) _=>two_faces G dz hU f)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,←Finset.mul_sum,Finset.card_univ,
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.angle_sum_eq_two_pi G.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dz).1)] at big
  simp only [nsmul_eq_mul] at big
  rw [Finset.sum_image vi.injOn,Finset.sum_image mi.injOn] at sumAll
  have main:=B18.Caps.Quad.B18Actual.QuadLedger.total G
  rw [sumAll] at main
  have hiW:=mul_le_mul_of_nonneg_left Classification.OwnerAreaBudget.maximum_upper.le (Nat.cast_nonneg (α:=ℝ) W.card)
  have mx:=Classification.OwnerAreaBudget.maximum_upper
  have deg:=incident_card_eq_neighbor_card G.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dz).1)
  change N=(neighbors G.center z).card at deg
  by_contra! high
  change 9<(neighbors G.center z).card at high
  have hn : (10:ℝ)≤N:=by exact_mod_cast (show 10≤N by omega)
  have nc : (W.card:ℝ)+17+2*(N:ℝ)=41:=by exact_mod_cast nb
  change (∑ i : Fin G.B,B18.Caps.Quad.B18Actual.QuadLedger.ownerCharge G i)+(∑ f∈O,area f upperRadius)≤17*(maximumArea+3/20) at charge
  change (∑ f : Star G z,area f.val upperRadius)+(∑ f : Star G z,area (mate G dz f) upperRadius)≤
    (N:ℝ)*(74/100)+9/4*(2*Real.pi) at big
  linarith only [big,charge,rest,main,hiW,mx,hn,nc,Real.pi_gt_d6]
end
end DiskCovering.N30.Lower.B17.DeepGeometry.DeepPairCeiling

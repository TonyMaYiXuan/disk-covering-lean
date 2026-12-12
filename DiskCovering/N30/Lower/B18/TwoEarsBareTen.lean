module

public import DiskCovering.N30.Lower.B18.TwoEarsRing
meta import DiskCovering.N30.Lower.B18.TwoEarsRing

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.N30.Lower.B18.OriginalEars B16.StarFaceGeometry B16.StarAngleSupport B16.TwoFiveStars
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped BigOperators
noncomputable section

private theorem scalar_fees {x : ℝ} (hx : x∈Set.Icc 0 Real.pi) :
    faceSupport x-0.46*x≤0.8571 ∧ faceSupport x+0.46*x≤1.8235 ∧
    faceSupport x+0.352*x≤1.6924 ∧ faceSupport x-0.074*x≤1.22265:=by
  have a:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.46) (C:=0.8571) (s:=-0.46) (cap:=0.8571) (by norm_num) (by norm_num) (by native_decide) hx
  have b:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=0.46) (C:=1.8235) (s:=0.46) (cap:=1.8235) (by norm_num) (by norm_num) (by native_decide) hx
  have c:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=0.352) (C:=1.6924) (s:=0.352) (cap:=1.6924) (by norm_num) (by norm_num) (by native_decide) hx
  have e:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.074) (C:=1.22265) (s:=-0.074) (cap:=1.22265) (by norm_num) (by norm_num) (by native_decide) hx
  exact ⟨by linarith only [a],b,c,by linarith only [e]⟩

private theorem paired {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity 0.352 d+chordCapacity (-(1/2)) d≤2.4453:=by
  let a:=Real.arcsin d
  let t:=Real.sqrt (1-d^2)
  have lo : 0≤a:=Real.arcsin_nonneg.mpr d0
  have hi : a≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  have sine : Real.sin a=d:=Real.sin_arcsin (by linarith only [d0]) d1
  have cos : Real.cos a=t:=Real.cos_arcsin _
  have single:=(scalar_fees (x:=a) ⟨lo,by linarith only [hi,Real.pi_pos]⟩).2.2.2
  simp only [faceSupport,sine,cos] at single
  have dt:=mul_nonneg d0 (Real.sqrt_nonneg (1-d^2))
  change max (d*(1+t)+0.352*a) (d*(1-t)+0.352*(Real.pi-a))+
    max (d*(1+t)+(-(1/2))*a) (d*(1-t)+(-(1/2))*(Real.pi-a))≤2.4453
  rw [max_eq_left (by linarith only [dt,hi] : d*(1-t)+(-(1/2))*(Real.pi-a)≤d*(1+t)+(-(1/2))*a),
    ←max_add_add_right]
  apply max_le
  · linarith only [single]
  · by_cases h : a≤1
    · have da:=Real.sin_le lo
      rw [sine] at da
      linarith only [da,h,Real.pi_lt_d6]
    · linarith only [d1,le_of_not_ge h,Real.pi_lt_d6]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem no_both_five (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10)
    {x y : Fin M.diagram.m} (xy : x≠y) (dx : x∈deepSites M.diagram.center) (dy : y∈deepSites M.diagram.center)
    (fx : (neighbors M.diagram.center x).card=5) (fy : (neighbors M.diagram.center y).card=5) : False :=by
  let D:=M.diagram
  have h:=same_region_tax D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D)
    (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1) (mem_interiorSites.mp (Finset.mem_sdiff.mp dy).1)
    xy fx fy (layer D (Q D) 3) (fun f hf=>at_deep D dx ((mem_star _ _).mp hf))
    (fun f hf=>at_deep D dy ((mem_star _ _).mp hf))
  change 54/100<coreTax D at h
  have paid:=ring_floor M hm hb two P whole
  rw [size] at paid
  have bill:=tax_area D (D.rho_lt.trans radius_lt_upperRadius)
  rw [ten_faces M P hm hb whole size] at bill
  norm_num at bill paid
  linarith only [h,bill,paid,Real.pi_gt_d6]

private theorem adjacent_bare (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10) (free : shellTriangles M.diagram=∅)
    {x y : Fin M.diagram.m} (xy : x≠y) (deep : deepSites M.diagram.center={x,y})
    (adj : VoronoiAdjacent M.diagram.center x y) : False:=by
  let D:=M.diagram
  let F:=layer D (Q D) 3
  let Z:=deepSites D.center
  let J:=Finset.univ.filter (fun f : D.Face=>x∈f.val ∧ y∈f.val)
  have dx : x∈Z:=by dsimp only [Z]; rw [deep];simp
  have dy : y∈Z:=by dsimp only [Z]; rw [deep];simp
  have zc : Z.card=2:=by dsimp only [Z]; rw [deep, Finset.card_pair xy]
  have jc : J.card=2:=interior_pair_faces_card D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1) adj
  have subset : J⊆F:=fun f h=>at_deep D dx (Finset.mem_filter.mp h).2.1
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have fee (f : D.Face) (hf : f∈F) :
      area f upperRadius-0.46*sector D Z f≤0.8571+
        (if f∈J then 1.8235-0.46*Real.pi-0.8571 else 0):=by
    by_cases hit : f∈J
    · have incl : Z⊆f.val:=by
        dsimp only [Z]; rw [deep]
        exact Finset.insert_subset (Finset.mem_filter.mp hit).2.1
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hit).2.2)
      have c:=Finset.card_sdiff_of_subset incl
      rw [f.card,zc] at c
      obtain ⟨s,ss⟩:=Finset.card_eq_one.mp (show (f.val\Z).card=1 by omega)
      have fs:=(Finset.mem_sdiff.mp (ss.symm ▸ Finset.mem_singleton_self s)).1
      have comp : sector D (Finset.univ\Z) f=angleAt s f:=by
        rw [sector_on,←Finset.inter_sdiff_assoc,Finset.inter_univ,ss,Finset.sum_singleton]
      have part : angleAt s f+sector D Z f=Real.pi:=by
        rw [←comp]
        change (∑ i∈Finset.univ\Z,angleAt i f)+(∑ i∈Z,angleAt i f)=_
        rw [Finset.sum_sdiff (Finset.subset_univ Z)]
        change sector D Finset.univ f=_
        rw [sector_on,Finset.inter_univ,face_angles]
      have scaled : area f upperRadius≤area f D.rho:=div_le_div_of_nonneg_left (abs_nonneg _)
        (by have h:=Classification.OwnerAreaBudget.positive_radius D;positivity)
        (by linarith only [pow_le_pow_left₀ D.radius_nonneg hU.le 2])
      rw [ite_eq_left hit]
      linarith only [scaled,face_bound D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f fs,
        (scalar_fees (angle_domain fs)).2.1,part]
    · have first : (f.val∩Z).Nonempty:=by
        by_contra no
        apply Finset.notMem_empty f (free ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
        intro u uf
        by_contra out
        exact no ⟨u,Finset.mem_inter.mpr ⟨uf,Finset.mem_sdiff.mpr ⟨(core_iff D _).mp hf uf,out⟩⟩⟩
      have one : (f.val∩Z).card=1:=by
        have pos:=Finset.card_pos.mpr first
        by_contra neq
        have all:=Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁:=f.val) (s₂:=Z)) (by rw [zc];omega)
        have incl:=Finset.inter_eq_right.mp all
        exact hit (Finset.mem_filter.mpr ⟨Finset.mem_univ _,incl dx,incl dy⟩)
      rw [ite_eq_right hit,add_zero]
      have bound:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.one_deep_at D (-0.46) 0.8571 (fun _ h=>by linarith only [(scalar_fees h).1]) hU f one
      linarith only [bound]
  have total:=Finset.sum_le_sum fee
  have fc : F.card=12:=ten_faces M P hm hb whole size
  have angular:=Classification.B17Profile.Path.SeventeenProfile.full_deep_angles D
  change (∑ f∈F,sector D Z f)=(Z.card:ℝ)*(2*Real.pi) at angular
  rw [zc] at angular
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,angular,Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr subset,Finset.sum_const,nsmul_eq_mul,fc,jc,Nat.cast_ofNat] at total
  have floor:=ring_floor M hm hb two P whole
  rw [size] at floor
  norm_num at floor total
  linarith only [floor,total,Real.pi_gt_d6,Real.pi_lt_d6]

private theorem apart_bare (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10) (free : shellTriangles M.diagram=∅)
    {x y : Fin M.diagram.m} (xy : x≠y) (deep : deepSites M.diagram.center={x,y})
    (apart : ¬VoronoiAdjacent M.diagram.center x y) : False:=by
  let D:=M.diagram
  let Z:=deepSites D.center
  let F:=layer D (Q D) 3
  let I:=Finset.univ.image P.insideFace
  let G:=layer D (Q D) 2
  let S:=layer D (Q D) 1
  let O:=layer D (Q D) 0
  let c:=fun f : D.Face=>area f upperRadius+0.352*sector D Z f
  let d:=fun f : D.Face=>area f upperRadius-(1/2)*sector D (Finset.univ\Q D) f
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have fc : F.card=12:=ten_faces M P hm hb whole size
  have ic : I.card=10:=by
    dsimp only [I]; rw [Finset.card_image_of_injective _ (Classification.B17Profile.Path.SeventeenProfile.inside_injective M P whole free), Finset.card_univ, Fintype.card_fin, size]
  have sub : I⊆F:=by
    intro f hf;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    have hs : (P.insideFace i).val⊆Q D:=by rw [←whole]; exact P.inside_subset i
    exact (core_iff D _).mpr hs
  have diff : (F\I).card=2:=by rw [Finset.card_sdiff_of_subset sub,fc,ic]
  have each (i : Fin P.size) : c (P.insideFace i)+d (P.outsideFace i)≤2.4453:=by
    have h:=Classification.B17Profile.Path.SeventeenProfile.rim_price_at M P 0.352 2.4453 (fun _=>paired) whole free i
    change area (P.insideFace i) upperRadius+0.352*sector D Z (P.insideFace i)+
      (area (P.outsideFace i) upperRadius-(1/2)*sector D (Finset.univ\originalBlock M.root) (P.outsideFace i))≤2.4453 at h
    rwa [show Finset.univ\originalBlock M.root=Finset.univ\Q D from congrArg (Finset.univ\·) whole] at h
  have pairs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at pairs
  have p10 : (P.size:ℕ)•(2.4453:ℝ)=10*2.4453:=by rw [size]; norm_num
  replace pairs:=pairs.trans_eq p10
  have inside : (∑ i,c (P.insideFace i))=∑ f∈I,c f:=
    (Finset.sum_image (Classification.B17Profile.Path.SeventeenProfile.inside_injective M P whole free).injOn).symm
  have outside : (∑ i,d (P.outsideFace i))=∑ f∈G,d f:=by
    have go:=Classification.B17Profile.Path.SeventeenProfile.outer_image M P whole
    have go' : Finset.image P.outsideFace Finset.univ=layer D (Q D) 2:=go.trans (congrArg (fun S=>layer D S 2) whole)
    rw [show G=Finset.univ.image P.outsideFace from go'.symm,Finset.sum_image (rim_faces_injective M P).injOn]
  rw [inside,outside] at pairs
  have one (f : D.Face) (hf : f∈F\I) : c f≤1.6924:=by
    have incl:=(core_iff D f).mp (Finset.mem_sdiff.mp hf).1
    have both : ¬(x∈f.val ∧ y∈f.val):=fun h=>apart (Classification.NineShellEars.face_adjacent D f xy h.1 h.2)
    have either : x∈f.val ∨ y∈f.val:=by
      by_contra neither
      apply Finset.notMem_empty f (free ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
      intro s hs
      by_contra shell
      have deepv : s∈Z:=Finset.mem_sdiff.mpr ⟨incl hs,shell⟩
      dsimp only [Z] at deepv; rw [deep, Finset.mem_insert, Finset.mem_singleton] at deepv
      rcases deepv with rfl|rfl
      · exact neither (Or.inl hs)
      · exact neither (Or.inr hs)
    have count : (f.val∩Z).card=1:=by
      dsimp only [Z]; rw [deep]
      rcases either with yes|yes
      · have no : y∉f.val:=fun h=>both ⟨yes,h⟩
        rw [Finset.inter_comm f.val,Finset.insert_inter_of_mem yes,Finset.singleton_inter_of_notMem no]
        simp
      · have no : x∉f.val:=fun h=>both ⟨h,yes⟩
        rw [Finset.inter_comm f.val,Finset.insert_inter_of_notMem no,Finset.singleton_inter_of_mem yes,Finset.card_singleton]
    exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.one_deep_at D 0.352 1.6924 (fun _ h=>(scalar_fees h).2.2.1) hU f count
  have rest:=Finset.sum_le_sum one
  rw [Finset.sum_const,diff] at rest
  have split:=Finset.sum_sdiff (f:=c) sub
  have block : (∑ f∈F,c f)+(∑ f∈G,d f)≤10*2.4453+2*1.6924:=by
    norm_num [nsmul_eq_mul] at rest
    linarith only [pairs,rest,split]
  have full:=Classification.B17Profile.Path.SeventeenProfile.full_deep_angles D
  change (∑ f∈F,sector D Z f)=(Z.card:ℝ)*(2*Real.pi) at full
  rw [show Z.card=2 by dsimp only [Z]; rw [deep, Finset.card_pair xy]] at full
  have turn:=flux M P whole
  dsimp only at turn
  rw [whole] at turn
  change (∑ f∈S,sector D (Q D) f)-(∑ f∈G,sector D (Finset.univ\Q D) f)=2*Real.pi at turn
  have land:=layers D (fun f=>area f upperRadius)
  change (∑ f∈O,area f upperRadius)+(∑ f∈S,area f upperRadius)+(∑ f∈G,area f upperRadius)+
    (∑ f∈F,area f upperRadius)=_ at land
  have low:=complete_boundary D M.root hb two hU (independent_only M hm hb).1
  change 20.28+(∑ f∈S,H D f)+(∑ f∈O,area f upperRadius)≤_ at low
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have soo:=Finset.sum_le_sum (s:=S) (fun f hf=>one_face D (1/2) ur hU.le hf)
  change (∑ f∈S,(area f upperRadius+(1/2)*sector D (Q D) f))≤∑ f∈S,H D f at soo
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at soo
  simp only [c,d,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at block
  norm_num at full
  linarith only [full,block,turn,low,land,soo,Real.pi_gt_d6]

/-- Both possibilities for the original deep edge rule out a ten-shell
core with no SSS face when the eighteen-owner disk has two outer ears. -/
theorem shell_nonempty (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10)
    {x y : Fin M.diagram.m} (xy : x≠y) (deep : deepSites M.diagram.center={x,y}) :
    (shellTriangles M.diagram).Nonempty:=by
  by_contra h
  have free:=Finset.not_nonempty_iff_eq_empty.mp h
  by_cases adjacency : VoronoiAdjacent M.diagram.center x y
  · exact adjacent_bare M P hm hb two whole size free xy deep adjacency
  · exact apart_bare M P hm hb two whole size free xy deep adjacency

end
end DiskCovering.N30.Lower.B18.TwoEars

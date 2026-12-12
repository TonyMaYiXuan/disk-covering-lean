module

public import DiskCovering.N30.Lower.B18.TwoEarsBareTen
meta import DiskCovering.N30.Lower.B18.TwoEarsBareTen

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ShortCaps
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.Geometry.UnitDiskVoronoi B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section

theorem ten_supports {x : ℝ} (hx : x∈Set.Icc 0 Real.pi) :
    faceSupport x≤1.2993 ∧ faceSupport x+0.625*x≤2.0343 ∧ faceSupport x-0.625*x≤0.7176 := by
  have a:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=0) (C:=1.2993) (cap:=1.2993) (by norm_num : ((0:ℚ):ℝ)=0) (by norm_num)
    (by native_decide) hx
  have b:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=0.625) (C:=2.0343) (cap:=2.0343) (by norm_num : ((0.625:ℚ):ℝ)=0.625)
    (by norm_num) (by native_decide) hx
  have c:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.625) (C:=0.7176) (cap:=0.7176) (by norm_num : ((-0.625:ℚ):ℝ)=-0.625)
    (by norm_num) (by native_decide) hx
  exact ⟨by linarith only [a],b,by linarith only [c]⟩

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem shell_count (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10)
    {x y : Fin M.diagram.m} (xy : x≠y) (deep : deepSites M.diagram.center={x,y}) :
    (shellTriangles M.diagram).card≤3 := by
  let D:=M.diagram
  let Z:=deepSites D.center
  let F:=layer D (Q D) 3
  let A:=shellTriangles D
  let J:=Finset.univ.filter (fun f : D.Face=>x∈f.val ∧ y∈f.val)
  have dx : x∈Z:=by dsimp only [Z]; rw [deep];simp
  have dy : y∈Z:=by dsimp only [Z]; rw [deep];simp
  have jc : (J.card:ℝ)≤2:=by
    by_cases edge : VoronoiAdjacent D.center x y
    · have exactTwo : J.card=2:=interior_pair_faces_card D.normalizedCover
        (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1) edge
      exact_mod_cast exactTwo.le
    · have empty : J=∅:=Finset.eq_empty_iff_forall_notMem.mpr (by
        intro f h
        exact edge (Classification.NineShellEars.face_adjacent D f xy (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp h).2.2))
      simp [empty]
  have inc : J⊆F:=fun f hf=>at_deep D dx (Finset.mem_filter.mp hf).2.1
  have sub : A⊆F:=fun f hf=>(core_iff D f).mpr ((Finset.mem_filter.mp hf).2.trans
      (fun _ hs=>(Finset.mem_filter.mp hs).1))
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have fee (f : D.Face) (hf : f∈F) :
      area f upperRadius+0.625*sector D Z f≤2.0343-(if f∈A then 0.735 else 0)+(if f∈J then 0.6485 else 0) := by
    by_cases pure : f∈A
    · have none : f.val∩Z=∅:=Finset.eq_empty_iff_forall_notMem.mpr (by
        intro v h
        obtain ⟨vf,vd⟩:=Finset.mem_inter.mp h
        exact (Finset.mem_sdiff.mp vd).2 ((Finset.mem_filter.mp pure).2 vf))
      have nj : f∉J:=fun h=>Finset.notMem_empty x (none ▸ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h).2.1,dx⟩)
      have scaled:=div_le_div_of_nonneg_left (abs_nonneg (orient (D.center (f.labels 0)) (D.center (f.labels 1)) (D.center (f.labels 2))))
        (show 0<2*D.rho^2 by have p:=Classification.OwnerAreaBudget.positive_radius D;positivity)
        (show 2*D.rho^2≤2*upperRadius^2 by linarith only [pow_le_pow_left₀ D.radius_nonneg hU.le 2])
      change area f upperRadius≤area f D.rho at scaled
      have pay:=face_bound D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f (f.labels_mem 0)
      rw [sector_on,none,Finset.sum_empty,ite_eq_left pure,ite_eq_right nj]
      linarith only [scaled,pay,(ten_supports (angle_domain (f.labels_mem 0))).1]
    have non : (f.val∩Z).Nonempty:=by
      by_contra no
      apply pure
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro v hv
      by_contra out
      exact no ⟨v,Finset.mem_inter.mpr ⟨hv,Finset.mem_sdiff.mpr ⟨(core_iff D f).mp hf hv,out⟩⟩⟩
    have cap : (f.val∩Z).card≤2:=by
      have t:=Finset.card_le_card (Finset.inter_subset_right (s₁:=f.val) (s₂:=Z))
      simpa only [Z,D,deep,Finset.card_pair xy] using t
    by_cases both : f∈J
    · have incl : Z⊆f.val:=by
        dsimp only [Z]; rw [deep]
        exact Finset.insert_subset (Finset.mem_filter.mp both).2.1
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp both).2.2)
      have count : (f.val∩Z).card=2:=by rw [Finset.inter_eq_right.mpr incl]; dsimp only [Z]; rw [deep, Finset.card_pair xy]
      have h:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.two_deep_at D 0.625 0.7176 (by norm_num) (fun _ h=>(ten_supports h).2.2) hU f count
      rw [ite_eq_right pure,ite_eq_left both]
      linarith only [h,Real.pi_lt_d6]
    · have one : (f.val∩Z).card=1:=by
        have pos:=Finset.card_pos.mpr non
        by_contra neq
        have all : f.val∩Z=Z:=Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [show Z.card=2 by dsimp only [Z]; rw [deep, Finset.card_pair xy]];omega)
        have incl : Z⊆f.val:=Finset.inter_eq_right.mp all
        exact both (Finset.mem_filter.mpr ⟨Finset.mem_univ _,incl dx,incl dy⟩)
      rw [ite_eq_right pure,ite_eq_right both,sub_zero,add_zero]
      exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.one_deep_at D 0.625 2.0343 (fun _ h=>(ten_supports h).2.1) hU f one
  have balance:=Finset.sum_le_sum fee
  have fc : F.card=12:=ten_faces M P hm hb whole size
  have count : Z.card=2:=by dsimp only [Z]; rw [deep, Finset.card_pair xy]
  have angular:=Classification.B17Profile.Path.SeventeenProfile.full_deep_angles D
  change (∑ f∈F,sector D Z f)=(Z.card:ℝ)*(2*Real.pi) at angular
  rw [count] at angular
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,angular,Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr sub,Finset.inter_eq_right.mpr inc,Finset.sum_const,nsmul_eq_mul,fc,Nat.cast_ofNat] at balance
  have floor:=ring_floor M hm hb two P whole
  rw [size] at floor
  change A.card≤3
  by_contra! four
  have high : (4:ℝ)≤A.card:=by exact_mod_cast (show 4≤A.card by omega)
  norm_num at floor balance
  linarith only [floor,balance,jc,high,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B18.TwoEars

module

public import DiskCovering.N30.Lower.B18.TwoEarsFive
meta import DiskCovering.N30.Lower.B18.TwoEarsFive

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

theorem unweighted_pair {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity 0 d+chordCapacity (-(1/2)) d≤2.0986:=by
  apply Classification.B16Profile.SixteenProfile.OnePath.joint_at (by norm_num) d0 d1
  · intro a ha
    exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.25) (C:=1.0493) (by norm_num) (by norm_num) (by native_decide) ha
  · intro a ha _
    linarith only [Real.sin_le_one a,ha]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem representatives (whole : originalBlock M.root=Q M.diagram) (size : P.size=10)
    (u : (shellTriangles M.diagram).card≤2) (K : Finset (Fin P.size)) (unique : Set.InjOn P.insideFace K) :
    ∃ V : Finset (Fin P.size),8≤V.card ∧ Set.InjOn P.insideFace V ∧ K⊆V ∧ 10≤V.card+((V.image P.insideFace)∩shellTriangles M.diagram).card:=by
  let D:=M.diagram
  let A:=shellTriangles D
  let I:=Finset.univ.image P.insideFace
  let E:=(Finset.univ : Finset (Fin P.size))
  have fiber (f : D.Face) : (E.filter (fun i=>P.insideFace i=f)).card≤1+(if f∈A then 1 else 0):=by
    by_cases pure : f∈A
    · rw [ite_eq_left pure];exact at_most_two_edges M P size f
    · rw [ite_eq_right pure,add_zero]
      apply Finset.card_le_one.mpr
      intro i hi j hj
      have ei:=(Finset.mem_filter.mp hi).2
      have ej:=(Finset.mem_filter.mp hj).2
      apply direct_inj M P whole (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ei.symm ▸ pure⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ej.symm ▸ pure⟩) (ei.trans ej.symm)
  have count:=Finset.sum_le_sum (s:=I) (fun f _=>fiber f)
  have all : E.filter (fun i=>P.insideFace i∈I)=E:=Finset.filter_eq_self.mpr (fun i _=>Finset.mem_image_of_mem _ (Finset.mem_univ i))
  simp only [Finset.sum_card_fiberwise_eq_card_filter,all,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_ite_mem,
    nsmul_eq_mul,Nat.cast_id,mul_one] at count
  have c : E.card=10:=by dsimp only [E]; rw [Finset.card_univ, Fintype.card_fin, size]
  have sub : (I∩A).card≤2:=(Finset.card_le_card Finset.inter_subset_right).trans u
  have indexOf (f : ↑I) : ∃i : Fin P.size,P.insideFace i=f.val ∧ (f.val∈K.image P.insideFace → i∈K):=by
    by_cases preferred : f.val∈K.image P.insideFace
    · obtain ⟨i,hi,eq⟩:=Finset.mem_image.mp preferred
      exact ⟨i,eq,fun _=>hi⟩
    obtain ⟨i,_,same⟩:=Finset.mem_image.mp f.property
    exact ⟨i,same,fun hit=>(preferred hit).elim⟩
  let pick:=fun f : ↑I=>(indexOf f).choose
  have eq (f : ↑I) : P.insideFace (pick f)=f.val:=(indexOf f).choose_spec.1
  have inj : Function.Injective pick:=fun f g e=>Subtype.ext ((eq f).symm.trans ((congrArg P.insideFace e).trans (eq g)))
  refine ⟨Finset.univ.image pick,?_,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]
    omega
  · intro i hi j hj same
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp hi
    obtain ⟨g,_,rfl⟩:=Finset.mem_image.mp hj
    exact congrArg pick (Subtype.ext ((eq f).symm.trans (same.trans (eq g))))

  · intro i hi
    let f : ↑I:=⟨P.insideFace i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have back : pick f=i:=unique ((indexOf f).choose_spec.2 (Finset.mem_image_of_mem _ hi)) hi (eq f)
    exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,back⟩
  · have all : (Finset.univ.image pick).image P.insideFace=I:=by
      ext f
      constructor
      · rintro hf
        obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · intro hf
        let t : ↑I:=⟨f,hf⟩
        exact Finset.mem_image.mpr ⟨pick t,Finset.mem_image_of_mem _ (Finset.mem_univ _),eq t⟩
    rw [all,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]
    change 10≤I.card+(I∩A).card
    omega

/-- At least eight distinct actual SSO/core pairs share the same original SS edge. -/
theorem core_limit (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10) (u : (shellTriangles M.diagram).card≤2) :
    let D:=M.diagram
    (∑ f∈layer D (Q D) 3,area f upperRadius)+(∑ f∈layer D (Q D) 2,collarDue D f)≤23.632:=by
  let D:=M.diagram
  let F:=layer D (Q D) 3
  let G:=layer D (Q D) 2
  let d:=collarDue D
  let c:=fun f : D.Face=>area f upperRadius
  obtain ⟨V,many,inj,_⟩:=representatives M P whole size u ∅ (by simp)
  let I:=V.image P.insideFace
  let J:=V.image P.outsideFace
  have line (i : Fin P.size) : c (P.insideFace i)+d (P.outsideFace i)≤2.0986:=by
    by_cases pure : P.insideFace i∈shellTriangles D
    · have pay:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.pure_pair_at M P 0 (1/2) 2.0986 (fun _=>unweighted_pair) whole i pure
      simpa only [c,d,collarDue,D,zero_mul,add_zero] using pay
    · have pay:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.paired_at M P whole i (deepSites D.center) (p:=1/2) (q:=0)
        (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem i)).2)
        (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem _)).2)
        (Classification.B17Profile.Ten.SeventeenProfile.nonpure_incidence M P whole pure).1 (fun _=>unweighted_pair)
      simpa only [c,d,collarDue,D,zero_mul,add_zero] using pay
  have fc : F.card=12:=ten_faces M P hm hb whole size
  have gc : G.card=10:=by dsimp only [G,D,layer];rw [←whole];convert (two_count M P whole).trans size
  have inside : I⊆F:=by
    intro f hf;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact (core_iff D _).mpr (by change _⊆Q M.diagram;rw [←whole];exact P.inside_subset i)
  have outside : J⊆G:=by
    have all:=Classification.B17Profile.Path.SeventeenProfile.outer_image M P whole
    have all' : G=Finset.univ.image P.outsideFace:=by dsimp only [G,D];rw [←whole,←all]
    rw [all']
    intro f hf;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have ic : I.card=V.card:=Finset.card_image_of_injOn inj
  have jc : J.card=V.card:=Finset.card_image_of_injective _ (rim_faces_injective M P)
  have p:=Finset.sum_le_sum (s:=V) (fun i _=>line i)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at p
  have inner : (∑ i∈V,c (P.insideFace i))=∑ f∈I,c f:=(Finset.sum_image inj).symm
  have outer : (∑ i∈V,d (P.outsideFace i))=∑ f∈J,d f:=(Finset.sum_image (rim_faces_injective M P).injOn).symm
  rw [inner,outer] at p
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have fees:=Finset.sum_le_sum (s:=F\I) (fun f _=>show c f≤1.2993 by
    change area f upperRadius≤1.2993
    linarith only [Classification.B17Profile.Marked.SeventeenProfile.scaled_face D hU.le f (f.labels_mem 0),(ten_supports (angle_domain (f.labels_mem 0))).1])
  have out:=Finset.sum_le_sum (s:=G\J) (fun f hf=>two_face D (1/2) 0.8224
    (fun _ ha=>by linarith only [half_support ha]) ur hU.le (Finset.mem_sdiff.mp hf).1)
  change (∑ f∈G\J,d f)≤∑ _∈G\J,(0.8224:ℝ) at out
  rw [Finset.sum_const,nsmul_eq_mul] at fees out
  have ci : ((F\I).card:ℝ)+(I.card:ℝ)=F.card:=by exact_mod_cast Finset.card_sdiff_add_card_eq_card inside
  have co : ((G\J).card:ℝ)+(J.card:ℝ)=G.card:=by exact_mod_cast Finset.card_sdiff_add_card_eq_card outside
  rw [ic,fc] at ci
  rw [jc,gc] at co
  norm_num only [Nat.cast_ofNat] at ci co
  have eight : (8:ℝ)≤V.card:=by exact_mod_cast many
  change (∑ f∈F,c f)+(∑ f∈G,d f)≤_
  linarith only [p,fees,out,ci,co,eight,Finset.sum_sdiff (f:=c) inside,Finset.sum_sdiff (f:=d) outside]

end
end DiskCovering.N30.Lower.B18.TwoEars

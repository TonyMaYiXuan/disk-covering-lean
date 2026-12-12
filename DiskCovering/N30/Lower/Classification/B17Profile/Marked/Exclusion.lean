module

public import DiskCovering.N30.Lower.Classification.B17Profile.Marked.Charge

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Marked.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (at_deep core_card core_iff layer physical rim_faces_injective sector)
open SevenArc.SeventeenProfile (nine_ear_free)
open Root (radius_lt_upperRadius upperRadius)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem impossible (hm : M.diagram.m=29) (hb : M.diagram.B=17) (size : P.size=9)
    {x y z : Fin M.diagram.m} (xy : x≠y) (xz : x≠z) (yz : y≠z) (deep : deepSites M.diagram.center={x,y,z})
    (f : M.diagram.Face) (labels : f.val={x,y,z}) (vx : (neighbors M.diagram.center x).card=5)
    (vy : (neighbors M.diagram.center y).card=6) : False := by
  let D:=M.diagram
  let Q:=interiorSites D.center
  let F:=layer D Q 3
  let I:=Finset.univ.image P.insideFace
  let G:=layer D Q 2
  let c:=bill D x y
  let d:=fun f : D.Face=>area f upperRadius-(1/2)*sector D (Finset.univ\Q) f
  obtain ⟨hall,_,T,_,cnt,_,_,_⟩:=physical M hm hb
  have st:=T.size_eq_shell_card.trans P.size_eq_shell_card.symm
  have fc : F.card=13:=by dsimp only [F,Q,D]; rw [core_card,←hall]; omega
  have free:=nine_ear_free M hm hb P size
  obtain ⟨K⟩:=patch D xy xz yz deep f labels
  obtain ⟨patchEq,tl,tm,tr,lm,lr,mr⟩:=outside_rim M P xy xz yz deep K hall free fc size
  have dx : x∈deepSites D.center:=by rw [deep]; simp
  have dy : y∈deepSites D.center:=by rw [deep]; simp
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨p0,p1,p2,p3⟩:=central_totals D xy K hU.le
  have rest : (∑ u∈F\I,c u)≤2*1.436+1.419+1.343:=by
    rw [patchEq,Finset.sum_insert (by simp [tl,tm,tr]),Finset.sum_insert (by simp [lm,lr]),Finset.sum_pair mr]
    change bill D x y K.t+(bill D x y K.l+(bill D x y K.m+bill D x y K.r))≤_
    linarith only [p0,p1,p2,p3]
  have pair (i : Fin P.size) : c (P.insideFace i)+d (P.outsideFace i)≤2.100:=by
    have h:=rim M P xy dx dy hall free i
    dsimp only at h
    dsimp only [c,d,Q,D]
    rw [show Finset.univ\originalBlock M.root=Finset.univ\interiorSites M.diagram.center from congrArg _ hall] at h
    exact h
  have pairs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pair i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    show (P.size:ℝ)=9 by exact_mod_cast size] at pairs
  have A : (∑ i,c (P.insideFace i))=∑ f∈I,c f:=(Finset.sum_image (Path.SeventeenProfile.inside_injective M P hall free).injOn).symm
  have B : (∑ i,d (P.outsideFace i))=∑ f∈G,d f:=by
    have e:=Path.SeventeenProfile.outer_image M P hall
    rw [show layer M.diagram (originalBlock M.root) 2=G by dsimp only [G,Q,D]; rw [hall]] at e
    rw [show G=Finset.univ.image P.outsideFace from e.symm,Finset.sum_image (rim_faces_injective M P).injOn]
  rw [A,B] at pairs
  have sub : I⊆F:=by
    intro g h; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact (core_iff D _).mpr (hall ▸ P.inside_subset i)
  have split:=Finset.sum_sdiff (f:=c) sub
  have bound : (∑ f∈F,c f)+(∑ f∈G,d f)≤24.534:=by
    norm_num at pairs
    linarith only [pairs,split,rest]
  have inclus {u : Fin D.m} (h : u∈deepSites D.center) : DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center u⊆F:=
    fun g hg=>at_deep D h ((mem_star _ _).mp hg)
  have charge (t : ℝ) {u : Fin D.m} (h : u∈deepSites D.center) :
      (∑ f∈F,if f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center u then t else 0)=((neighbors D.center u).card:ℝ)*t:=by
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr (inclus h),Finset.sum_const,nsmul_eq_mul,
      star_card D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp h).1)]
  have angle {u : Fin D.m} (h : u∈deepSites D.center) : (∑ f∈F,angleAt u f)=2*Real.pi:=
    all_angles D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp h).1) (inclus h)
  have low:=ring_core M P hm hb hall
  change 7.79*(2*Real.pi)-17*1.6738+Real.pi≤(∑ f∈F,area f upperRadius)+(∑ f∈G,d f) at low
  simp only [c,bill,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,angle dx,angle dy,
    charge _ dx,charge _ dy] at bound
  dsimp only [D] at bound
  simp only [vx,vy] at bound
  norm_num at bound
  linarith only [bound,low,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.Classification.B17Profile.Marked.SeventeenProfile

namespace DiskCovering.N30.Lower.Classification.B17Profile.Marked.SeventeenProfile
open Path.SeventeenProfile (nine_deep_triangle)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical
noncomputable section

def NineSixOnly {ρ : ℝ} (M : StrictModel ρ) : Prop :=
  ∀ P : Data M.diagram.center (originalBlock M.root), P.size=9 →
    ∃ f : M.diagram.Face,f.val=deepSites M.diagram.center ∧
      ∀ z∈f.val,(neighbors M.diagram.center z).card=6

theorem nine_six_only {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=29) (hb : M.diagram.B=17) :
    NineSixOnly M := by
  intro P size
  let D:=M.diagram
  obtain ⟨f,deep,h|h⟩:=nine_deep_triangle M hm hb P size
  · exact ⟨f,deep,h⟩
  · let d:=fun u : Fin D.m=>(neighbors D.center u).card
    change f.val.image d={5,6,7} at h
    have m5 : 5∈f.val.image d:=by rw [h]; simp
    have m6 : 6∈f.val.image d:=by rw [h]; simp
    have m7 : 7∈f.val.image d:=by rw [h]; simp
    obtain ⟨x,fx,dx⟩:=Finset.mem_image.mp m5
    obtain ⟨y,fy,dy⟩:=Finset.mem_image.mp m6
    obtain ⟨z,fz,dz⟩:=Finset.mem_image.mp m7
    have xy : x≠y:=fun e=>by have v:=congrArg d e; omega
    have xz : x≠z:=fun e=>by have v:=congrArg d e; omega
    have yz : y≠z:=fun e=>by have v:=congrArg d e; omega
    have labels:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.face_vertices_of_three D.normalizedCover f xy xz yz fx fy fz
    exact False.elim (SeventeenProfile.impossible M P hm hb size xy xz yz (deep.symm.trans labels) f labels dx dy)

end
end DiskCovering.N30.Lower.Classification.B17Profile.Marked.SeventeenProfile
